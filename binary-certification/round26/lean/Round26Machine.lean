import Round24CostMicro

namespace SmallDiameterColoring.SIM26

inductive Test
  | empty (bank : Nat)
  | head (bank : Nat) (bit : Bool)
  | not (test : Test)
  deriving Inhabited

inductive Op
  | push (bank : Nat) (bit : Bool)
  | pop (bank : Nat)
  | transfer (src dst : Nat)
  deriving Inhabited

inductive Code
  | skip
  | seq (left right : Code)
  | atom (op : Op)
  | branch (test : Test) (yes no : Code)
  | loop (test : Test) (body : Code)
  | dispatch (bank : Nat) (choices : Array Code) (fallback : Code)
  | unaryEq (bank value : Nat) (yes no : Code)
  deriving Inhabited

def seqs (commands : List Code) : Code := commands.foldr .seq .skip
def pushBit (dst : Nat) (b : Bool) : Code := .atom (.push dst b)
def dec (src : Nat) : Code := .atom (.pop src)
def inc (dst : Nat) : Code := pushBit dst false
def clear (bank : Nat) : Code := .loop (.not (.empty bank)) (dec bank)
def reverseMove (src dst : Nat) : Code :=
  .loop (.not (.empty src)) (.atom (.transfer src dst))

def copy (src dst : Nat) : Code := if src = dst then .skip else
  seqs [clear 93,clear dst,reverseMove src 93,
    .loop (.not (.empty 93))
      (.branch (.head 93 true) (seqs [dec 93,pushBit src true,pushBit dst true])
        (seqs [dec 93,inc src,inc dst]))]

def set (dst value : Nat) : Code :=
  seqs (clear dst :: List.replicate value (inc dst))

def eq (src value : Nat) (yes no : Code) : Code :=
  seqs [copy src 95,.unaryEq 95 value yes no]

/-- Writing ROM operands uses a logarithmic literal instead of placing one
    instruction per unary symbol in the finite table. -/
def setWide (dst value : Nat) : Code :=
  seqs (clear dst :: value.bits.reverse.map (fun b =>
    seqs [clear 92,copy dst 92,reverseMove 92 dst,if b then inc dst else .skip]))

inductive Instr
  | halt
  | jump (target : Nat)
  | step (op : Op) (target : Nat)
  | test (test : Test) (yes no : Nat)
  | select (bank whenEmpty whenPresent : Nat)
  deriving Inhabited

/-- Each table cell denotes a fixed local instruction over bit stacks.
    Targets are addresses in the finite table. -/
abbrev Table := Array Instr

private def emit (table : Table) (instruction : Instr) : Table × Nat :=
  let addr := table.size
  (table.push instruction,addr)

partial def lower (code : Code) (next : Nat) (table : Table) : Table × Nat :=
  match code with
  | .skip => (table,next)
  | .seq a b =>
    let (table,bpc) := lower b next table
    lower a bpc table
  | .atom op => emit table (.step op next)
  | .branch condition yes no =>
    let (table,ypc) := lower yes next table
    let (table,npc) := lower no next table
    emit table (.test condition ypc npc)
  | .loop condition body =>
    let anchor := table.size
    let (table,bodyPC) := lower body anchor (table.push .halt)
    (table.set! anchor (.test condition bodyPC next),anchor)
  | .unaryEq target value yes no =>
    let (table,ypc) := lower yes next table
    let (table,npc) := lower no next table
    let first := emit table (.select target ypc npc)
    (List.range value).foldl (fun (t,pc) _ => emit t (.select target npc pc)) first
  | .dispatch bank choices fallback =>
    let (table,failPC) := lower fallback next table
    choices.foldr (fun branch (t, continuation) =>
      let (t,target) := lower branch next t
      emit t (.select bank target continuation)) (table,failPC)

structure BinaryProgram where
  table : Table
  start : Nat

def compile (code : Code) : BinaryProgram :=
  let (table,start) := lower code 0 #[.halt]
  ⟨table,start⟩

abbrev Banks := Fin 96
def bank (i : Nat) : Banks := ⟨i % 96, Nat.mod_lt _ (by decide)⟩

def testResult (read : Nat → Option Bool) : Test → Bool
  | .empty k => (read k).isNone
  | .head k b => read k == some b
  | .not t => !testResult read t

abbrev Stmt (L : Type) := Turing.TM2.Stmt (fun _ : Banks => Bool) L (Option Bool)

def compileTest {L : Type} (yes no : Stmt L) : Test → Stmt L
  | .empty k => .peek (bank k) (fun _ bit => bit) (.branch Option.isNone yes no)
  | .head k b => .peek (bank k) (fun _ bit => bit) (.branch (· == some b) yes no)
  | .not t => compileTest no yes t

def finiteMachine (program : BinaryProgram) : Turing.FinTM2 where
  K := Banks
  k₀ := 0
  k₁ := 1
  Γ := fun _ => Bool
  Λ := Fin (program.table.size+1)
  main := ⟨program.start % (program.table.size+1), Nat.mod_lt _ (by omega)⟩
  σ := Option Bool
  initialState := none
  m := fun pc =>
    let jump := fun j => Turing.TM2.Stmt.goto (fun _ =>
      (⟨j % (program.table.size+1), Nat.mod_lt _ (by omega)⟩ : Fin (program.table.size+1)))
    match program.table[pc.val]?.getD .halt with
    | .halt => .load (fun _ => none) .halt
    | .jump target => jump target
    | .test t yes no => compileTest (jump yes) (jump no) t
    | .step (.push k b) j => .push (bank k) (fun _ => b) (jump j)
    | .step (.pop k) j => .pop (bank k) (fun _ v => v) (jump j)
    | .step (.transfer k l) j =>
      .pop (bank k) (fun _ v => v) (.push (bank l) (Option.getD · false) (jump j))
    | .select k whenEmpty whenPresent =>
      .pop (bank k) (fun _ bit => bit) (.branch Option.isNone (jump whenEmpty) (jump whenPresent))

structure TestState where
  pc : Nat
  tapes : Array (List Bool)
  deriving Inhabited

def testInitial (p : BinaryProgram) (input : List Bool) : TestState :=
  ⟨p.start,(Array.replicate 96 []).set! 0 input⟩

/-- Array-backed execution of the very same finite ROM. Each transition
    reads at most one head and changes at most two tape heads. -/
def tableStep (p : BinaryProgram) (s : TestState) : Option TestState :=
  let read := fun k => s.tapes[k % 96]?.getD []
  let push := fun k bit => s.tapes.set! (k % 96) (bit :: read k)
  let pop := fun k => s.tapes.set! (k % 96) (read k).tail
  let next := fun pc tapes => some (TestState.mk pc tapes)
  match p.table[s.pc]?.getD .halt with
  | .halt => none
  | .jump j => next j s.tapes
  | .test t yes no => next (if testResult (fun k => (read k).head?) t then yes else no) s.tapes
  | .step (.push k b) j => next j (push k b)
  | .step (.pop k) j => next j (pop k)
  | .step (.transfer k l) j =>
    let popped := pop k
    next j (popped.set! (l % 96) ((read k).headD false :: (popped[l % 96]?.getD [])))
  | .select k whenEmpty whenPresent => next (if (read k).isEmpty then whenEmpty else whenPresent) (pop k)

def executeTable (p : BinaryProgram) (input : List Bool) (fuel : Nat) :
    Nat × Bool × List Bool × List Bool := Id.run do
  let mut state := testInitial p input
  for i in [0:fuel] do
    match tableStep p state with
    | none => return (i,true,state.tapes[1]?.getD [],state.tapes[8]?.getD [])
    | some s => state := s
  return (fuel,false,state.tapes[1]?.getD [],state.tapes[8]?.getD [])

end SmallDiameterColoring.SIM26



