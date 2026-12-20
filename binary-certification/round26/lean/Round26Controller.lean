import Round26Heap
import Round26Output
import Round24CostApplications

namespace SmallDiameterColoring.SIM26
open SIM14
open SIM16.Expansion
open SIM23 (bitProgram)

structure Row where
  op : Nat
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  deriving Inhabited, Repr, BEq, Hashable

structure Catalog where
  entry : Nat
  rows : Array Row
  deriving Inhabited

structure CatalogState where
  rows : Array Row
  seen : Std.HashMap Row Nat
  deriving Inhabited

private def newRow (state : CatalogState) (row : Row) : CatalogState × Nat :=
  match state.seen[row]? with
  | some known => (state,known)
  | none =>
    let slot := state.rows.size
    (⟨state.rows.push row,state.seen.insert row slot⟩,slot)
mutual
partial def addExpr (labels : List (Nat × Nat)) (rows : CatalogState) : Expr → CatalogState × Nat
  | .var i => newRow rows ⟨0,i,0,0⟩
  | .lit n => newRow rows ⟨if n≤1 then 1 else 12,n,0,0⟩
  | .nil => newRow rows ⟨2,0,0,0⟩
  | .pair left right =>
    let (rows,a) := addExpr labels rows left
    let (rows,b) := addExpr labels rows right
    newRow rows ⟨3,a,b,0⟩
  | .fst value =>
    let (rows,a) := addExpr labels rows value
    newRow rows ⟨4,a,0,0⟩
  | .snd value =>
    let (rows,a) := addExpr labels rows value
    newRow rows ⟨5,a,0,0⟩
  | .isnil value =>
    let (rows,a) := addExpr labels rows value
    newRow rows ⟨6,a,0,0⟩
  | .ite cond yes no =>
    let (rows,a) := addExpr labels rows cond
    let (rows,b) := addExpr labels rows yes
    let (rows,c) := addExpr labels rows no
    newRow rows ⟨7,a,b,c⟩
  | .letE value body =>
    let (rows,a) := addExpr labels rows value
    let (rows,b) := addExpr labels rows body
    newRow rows ⟨8,a,b,0⟩
  | .call label es =>
    match (labels.find? (fun p => p.1 == label)).map Prod.snd with
    | none => newRow rows ⟨12,0,0,0⟩
    | some body =>
      let (rows,a) := addArgs labels rows es
      newRow rows ⟨9,body,a,0⟩
  | .bin _ _ _ => newRow rows ⟨12,0,0,0⟩

partial def addArgs (labels : List (Nat × Nat)) (rows : CatalogState) :
    List Expr → CatalogState × Nat
  | [] => newRow rows ⟨10,0,0,0⟩
  | e::es =>
    let (rows,a) := addExpr labels rows e
    let (rows,b) := addArgs labels rows es
    newRow rows ⟨11,a,b,0⟩
end

def buildCatalog (p : Program) (e : Expr) : Catalog := Id.run do
  let labels := p.zipIdx |>.map (fun (row,i) => (row.1,i))
  let mut rows : CatalogState := ⟨Array.replicate p.length (Row.mk 12 0 0 0),{}⟩
  for (definition,i) in p.zipIdx do
    let (newRows,root) := addExpr labels rows definition.2
    rows := { newRows with rows := newRows.rows.set! i (newRows.rows[root]?.getD ⟨12,0,0,0⟩) }
  let (result,entry) := addExpr labels rows e
  return ⟨entry,result.rows⟩

private def fault : Code := set 8 1
private def ret : Code := set 7 3
private def eval : Code := clear 7
private def checked (t : Test) (command : Code) : Code := .branch t command fault

-- Tape 9 holds the postfix operand stack during initialization and the
-- continuation stack during execution. Registers 19 and 20 stage fields.
private def framePush (tag first second third : Nat) : Code :=
  seqs [putNat third 9,putNat second 9,putNat first 9,set 19 tag,putNat 19 9]
private def framePop : Code :=
  seqs [getNat 9 10,getNat 9 11,getNat 9 12,getNat 9 13]

private def constantFrame (tag : Nat) : Code := framePush tag 20 20 20

def loadInput : Code :=
  let atom := seqs [
    clear 11,
    .branch (.head 0 true)
      (seqs [dec 0,checked (.head 0 true) (seqs [dec 0,inc 11])]) .skip,
    checked (.head 0 false) (seqs [dec 0,clear 10,clear 12,heapAlloc 10 11 12 5,putNat 5 9])]
  let nilOrAtom := seqs [dec 0,
    .branch (.empty 0) fault
      (.branch (.head 0 true) (seqs [dec 0,atom]) (seqs [dec 0,putNat 20 9]))]
  let pair := seqs [dec 0,getNat 9 12,getNat 9 11,set 10 1,heapAlloc 10 11 12 5,putNat 5 9]
  seqs [.loop (.not (.empty 0))
    (.branch (.empty 8) (.branch (.head 0 true) pair nilOrAtom) (clear 0)),
    getNat 9 4, checked (.empty 9) .skip]

private def dispatchOn (bank : Nat) (rows : List Code) : Code :=
  seqs [copy bank 94,.dispatch 94 rows.toArray fault]

private def operandBits (value : Nat) : List Bool :=
  (value.bits.reverse.flatMap fun b => [true,b]) ++ [false]

private def rowCode (row : Row) : Code :=
  let word := [row.op,row.a,row.b,row.c].flatMap operandBits
  seqs (clear 26 :: word.reverse.map (pushBit 26))

private def getOperand (dst : Nat) : Code :=
  seqs [clear dst,
    .loop (.head 26 true)
      (seqs [dec 26,copy dst 25,reverseMove 25 dst,
        .branch (.head 26 true) (inc dst) .skip,dec 26]),
    dec 26]

private def fetch (catalog : Catalog) : Code :=
  seqs [copy 6 94,.dispatch 94 (catalog.rows.map rowCode) fault,
    .branch (.empty 8) (seqs ([10,11,12,13].map getOperand)) .skip]
private def project (ptr : Nat) (next : Code) : Code :=
  seqs [heapRead ptr 14 15 16,eq 14 1 next fault]

private def allocatePair (a b dst : Nat) : Code :=
  seqs [set 21 1,heapAlloc 21 a b dst]

def variableCode : Code :=
  seqs [copy 4 18,copy 11 17,
    .loop (.not (.empty 17))
      (.branch (.empty 8)
        (seqs [project 18 (copy 16 18),dec 17]) (clear 17)),
    .branch (.empty 8) (project 18 (seqs [copy 15 5,ret])) .skip]

private def evaluateRow : Code :=
  dispatchOn 10 [
    variableCode,
    seqs [clear 21,heapAlloc 21 11 20 5,ret],
    seqs [clear 5,ret],
    seqs [framePush 0 12 4 20,copy 11 6],
    seqs [constantFrame 2,copy 11 6],
    seqs [constantFrame 3,copy 11 6],
    seqs [constantFrame 4,copy 11 6],
    seqs [framePush 5 12 13 4,copy 11 6],
    seqs [framePush 6 12 4 20,copy 11 6],
    seqs [framePush 7 11 20 20,copy 12 6,set 7 1]]

private def stepArgs : Code :=
  eq 10 10 (seqs [clear 5,set 7 2])
    (eq 10 11 (seqs [framePush 8 12 4 20,copy 11 6,eval]) fault)

private def returnArgs : Code :=
  seqs [framePop,.branch (.empty 8)
    (eq 10 9 (allocatePair 11 5 5)
      (eq 10 7 (seqs [copy 5 4,copy 11 6,eval]) fault)) .skip]

private def returnValue : Code :=
  .branch (.empty 9) (set 7 4) (seqs [framePop,.branch (.empty 8)
    (dispatchOn 10 [
      seqs [framePush 1 5 20 20,copy 11 6,copy 12 4,eval],
      allocatePair 11 5 5,
      project 5 (copy 15 5),
      project 5 (copy 16 5),
      seqs [.branch (.empty 5) (set 22 1) (clear 22),
        clear 21,heapAlloc 21 22 20 5],
      seqs [heapRead 5 14 15 16,
        eq 14 0
          (seqs [.branch (.empty 15) (copy 12 6) (copy 11 6),copy 13 4,eval])
          fault],
      seqs [allocatePair 5 12 4,copy 11 6,eval],
      fault,
      seqs [framePush 9 5 20 20,copy 11 6,copy 12 4,set 7 1]]) .skip])

def runController (catalog : Catalog) : Code :=
  seqs [.loop (.not (.empty 23))
      (.branch (.empty 8)
        (seqs [
          eq 7 0 (set 24 1) (eq 7 1 (set 24 1) (clear 24)),
          .branch (.empty 24) .skip (fetch catalog),
          .branch (.empty 8)
            (dispatchOn 7 [evaluateRow,stepArgs,returnArgs,returnValue,clear 23])
            (clear 23)])
        (clear 23))]

private def finishController (catalog : Catalog) : Code :=
  seqs [loadInput,set 23 1,runController catalog,
    .branch (.empty 8) emitAnswer .skip,
    .branch (.empty 8)
      (seqs (((List.range 96).filter (· != 1)).map clear))
      (clear 1)]

def controller (catalog : Catalog) : Code :=
  seqs [setWide 6 catalog.entry,finishController catalog]

def binaryProgram (p : Program) (entry : Expr) : BinaryProgram :=
  compile (controller (buildCatalog (bitProgram p) (expandExpr entry)))

open D3C65 in
def ordinaryBinary : BinaryProgram :=
  binaryProgram OrdinaryControl20.articleControlProgram20 OrdinaryControl20.articleControlBody20

open D3C65 in
def gainBinary : BinaryProgram :=
  binaryProgram Gain.Control21.gainControlProgram21 Gain.Control21.gainArticleBody21

open D3C65 in
def identityBinary : BinaryProgram :=
  binaryProgram Identity22.program22 Identity22.entry22


private def moveRow (d : Nat) (row : Row) : Row :=
  match row.op with
  | 3 | 8 | 9 | 11 => { row with a := d+row.a, b := d+row.b }
  | 4 | 5 | 6 => { row with a := d+row.a }
  | 7 => { row with a := d+row.a, b := d+row.b, c := d+row.c }
  | _ => row

private def commonCode (ordinary gain identity : Catalog) : Code :=
  let a := ordinary.rows.size
  let b := a+gain.rows.size
  let merged := ⟨ordinary.entry,ordinary.rows ++ gain.rows.map (moveRow a) ++
    identity.rows.map (moveRow b)⟩
  let pick : Bool → Code → Code → Code := fun bit yes no => .branch (.head 0 bit)
    (seqs [dec 0,yes]) (checked (.head 0 (!bit)) (seqs [dec 0,no]))
  seqs [pick false
    (pick false (setWide 6 ordinary.entry) (setWide 6 (a+gain.entry)))
    (pick false (setWide 6 (b+identity.entry)) fault),finishController merged]

def tagInput (which : Nat) (bits : List Bool) : List Bool :=
  (if which=0 then [false,false] else if which=1 then [false,true]
    else if which=2 then [true,false] else [true,true]) ++ bits

open D3C65 in
def commonControllerCode : Code :=
  let ordinary := buildCatalog (bitProgram OrdinaryControl20.articleControlProgram20)
    (expandExpr OrdinaryControl20.articleControlBody20)
  let gain := buildCatalog (bitProgram Gain.Control21.gainControlProgram21)
    (expandExpr Gain.Control21.gainArticleBody21)
  let identity := buildCatalog (bitProgram Identity22.program22) (expandExpr Identity22.entry22)
  commonCode ordinary gain identity

def commonBinary : BinaryProgram := compile commonControllerCode

def commonMachine : Turing.FinTM2 := finiteMachine commonBinary

end SmallDiameterColoring.SIM26




