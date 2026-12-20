import Round24ControlTaggedRead

namespace SmallDiameterColoring.SIM25.Dispatch
open SIM24.Control
open SIM16.UnaryAddress (unaryReference)
open BinaryEquality10 (frame)
open Round23.Memory (cellCode)

inductive PairPC
  | start | leftTag | leftDigit | middle | rightTag | rightDigit | last | done | fault
  deriving DecidableEq, Fintype

def jump (c : PairPC) : PortStmt 3 PairPC := .load (fun _ => none) (.goto (fun _ => c))
def checkBit (b : Bool) (q : PortStmt 3 PairPC) : PortStmt 3 PairPC :=
  .pop 0 (fun _ x => x) (.branch (· == some b) q (jump .fault))

def parseTag (zero one : PairPC) : PortStmt 3 PairPC :=
  .pop 0 (fun _ x => x)
    (.branch Option.isNone (jump .fault)
      (.branch (fun b => b.getD false) (jump one) (jump zero)))

def pairProgram : PairPC → PortStmt 3 PairPC
  | .start => checkBit true (checkBit true
      (.push 1 (fun _ => true) (.push 2 (fun _ => true) (jump .leftTag))))
  | .leftTag => parseTag .middle .leftDigit
  | .leftDigit => checkBit false (.push 1 (fun _ => false) (jump .leftTag))
  | .middle => checkBit true (jump .rightTag)
  | .rightTag => parseTag .last .rightDigit
  | .rightDigit => checkBit false (.push 2 (fun _ => false) (jump .rightTag))
  | .last => checkBit false (jump .done)
  | .done | .fault => .halt

def pairStep := Turing.TM2.step pairProgram

def pairBanks (raw a b : List Bool) (k : Fin 3) : List Bool :=
  if k=0 then raw else if k=1 then a else b

def pairCfg (pc : Option PairPC) (r : Reg) (raw a b : List Bool) : PortCfg 3 PairPC :=
  ⟨pc,r,pairBanks raw a b⟩

private theorem upd0 (x a b y : List Bool) :
    Function.update (pairBanks x a b) 0 y = pairBanks y a b := by
  funext i; fin_cases i <;> simp [pairBanks]
private theorem upd1 (x a b y : List Bool) :
    Function.update (pairBanks x a b) 1 y = pairBanks x y b := by
  funext i; fin_cases i <;> simp [pairBanks]
private theorem upd2 (x a b y : List Bool) :
    Function.update (pairBanks x a b) 2 y = pairBanks x a y := by
  funext i; fin_cases i <;> simp [pairBanks]

macro "pair_step" : tactic => `(tactic|
  simp [pairStep,pairCfg,pairProgram,checkBit,parseTag,jump,Turing.TM2.step,
    Turing.TM2.stepAux,pairBanks,upd0,upd1,upd2])

abbrev PairRun (a b : PortCfg 3 PairPC) (k : Nat) :=
  Turing.EvalsToInTime pairStep a (some b) k

private def onePair {a b : PortCfg 3 PairPC} (h : pairStep a = some b) : PairRun a b 1 :=
  ⟨⟨1,h⟩,le_rfl⟩

private theorem seq {a b c : PortCfg 3 PairPC} {m n : Nat} (h : PairRun a b m)
    (h' : PairRun b c n) : Nonempty (PairRun a c (m+n)) :=
  ⟨by simpa only [Nat.add_comm] using Turing.EvalsToInTime.trans pairStep m n _ _ _ h h'⟩

private theorem unarys (k : Nat) (t : List Bool) :
    unaryReference k++false::t = unaryReference (k+1)++t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change false::(unaryReference k++false::t) = false::(unaryReference (k+1)++t)
    rw [ih]

private theorem left_read (k : Nat) (tail l r : List Bool) (flag : Reg) :
    Nonempty (PairRun (pairCfg (some .leftTag) flag (frame (unaryReference k)++tail) l r)
      (pairCfg (some .middle) none tail (unaryReference k++l) r) (2*k+1)) := by
  induction k generalizing l flag with
  | zero =>
    change Nonempty (PairRun (pairCfg (some .leftTag) flag (false::tail) l r)
      (pairCfg (some .middle) none tail l r) 1)
    exact ⟨onePair (by pair_step)⟩
  | succ k ih =>
    let rest := frame (unaryReference k)++tail
    have a : PairRun (pairCfg (some .leftTag) flag (true::false::rest) l r)
        (pairCfg (some .leftDigit) none (false::rest) l r) 1 := onePair (by pair_step)
    have b : PairRun (pairCfg (some .leftDigit) none (false::rest) l r)
        (pairCfg (some .leftTag) none rest (false::l) r) 1 := onePair (by pair_step)
    obtain ⟨prefixRun⟩ := seq a b
    obtain ⟨tailRun⟩ := ih (false::l) none
    obtain ⟨whole⟩ := seq prefixRun tailRun
    rw [unarys] at whole
    have bound : 1+1+(2*k+1)=2*(k+1)+1 := by omega
    rw [bound] at whole
    exact ⟨whole⟩

private theorem right_read (k : Nat) (tail l r : List Bool) (flag : Reg) :
    Nonempty (PairRun (pairCfg (some .rightTag) flag (frame (unaryReference k)++tail) l r)
      (pairCfg (some .last) none tail l (unaryReference k++r)) (2*k+1)) := by
  induction k generalizing r flag with
  | zero =>
    change Nonempty (PairRun (pairCfg (some .rightTag) flag (false::tail) l r)
      (pairCfg (some .last) none tail l r) 1)
    exact ⟨onePair (by pair_step)⟩
  | succ k ih =>
    let rest := frame (unaryReference k)++tail
    have a : PairRun (pairCfg (some .rightTag) flag (true::false::rest) l r)
        (pairCfg (some .rightDigit) none (false::rest) l r) 1 := onePair (by pair_step)
    have b : PairRun (pairCfg (some .rightDigit) none (false::rest) l r)
        (pairCfg (some .rightTag) none rest l (false::r)) 1 := onePair (by pair_step)
    obtain ⟨prefixRun⟩ := seq a b
    obtain ⟨tailRun⟩ := ih (false::r) none
    obtain ⟨whole⟩ := seq prefixRun tailRun
    rw [unarys] at whole
    have bound : 1+1+(2*k+1)=2*(k+1)+1 := by omega
    rw [bound] at whole
    exact ⟨whole⟩

theorem split_pair (a b : Nat) (tail : List Bool) (r : Reg) :
    Nonempty (PairRun (pairCfg (some .start) r (cellCode (.pair a b)++tail) [] [])
      (pairCfg none none tail (inputAddress a) (inputAddress b)) (2*a+2*b+6)) := by
  let rest := frame (unaryReference b)++(false::tail)
  have enter : PairRun (pairCfg (some .start) r (cellCode (.pair a b)++tail) [] [])
      (pairCfg (some .leftTag) none (frame (unaryReference a)++(true::rest)) [true] [true]) 1 :=
    onePair (by simp only [cellCode,InputEncoding10.words,List.cons_append,List.nil_append,rest,List.append_assoc]; pair_step)
  obtain ⟨left⟩ := left_read a (true::rest) [true] [true] none
  have middle : PairRun (pairCfg (some .middle) none (true::rest) (inputAddress a) [true])
      (pairCfg (some .rightTag) none rest (inputAddress a) [true]) 1 := onePair (by pair_step)
  obtain ⟨right⟩ := right_read b (false::tail) (inputAddress a) [true] none
  have finish : PairRun (pairCfg (some .last) none (false::tail) (inputAddress a) (inputAddress b))
      (pairCfg (some .done) none tail (inputAddress a) (inputAddress b)) 1 := onePair (by pair_step)
  have stop : PairRun (pairCfg (some .done) none tail (inputAddress a) (inputAddress b))
      (pairCfg none none tail (inputAddress a) (inputAddress b)) 1 := onePair rfl
  obtain ⟨ab⟩ := seq enter left
  obtain ⟨abc⟩ := seq ab middle
  obtain ⟨abcd⟩ := seq abc right
  obtain ⟨abcde⟩ := seq abcd finish
  obtain ⟨all⟩ := seq abcde stop
  convert (Nonempty.intro all) using 2 <;> omega

#print axioms split_pair
end SmallDiameterColoring.SIM25.Dispatch
