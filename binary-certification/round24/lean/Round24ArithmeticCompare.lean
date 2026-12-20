import Round23ArithmeticCatalog
import Mathlib.Computability.TMComputable

namespace SmallDiameterColoring.SIM24.ArithmeticCompare
open SIM14 (evalOp)
open SIM16.Binary

inductive Test where
  | eq | lt | le
  deriving DecidableEq, Fintype

def Test.result (test : Test) (lt same : Bool) : Bool :=
  match test with
  | .eq => same
  | .lt => lt
  | .le => lt || same

abbrev Registers := Option Bool × Option Bool × Bool × Bool × Test
abbrev Statement := Turing.TM2.Stmt (fun _ : Fin 3 => Bool) Unit Registers
abbrev Config := Turing.TM2.Cfg (fun _ : Fin 3 => Bool) Unit Registers

def stackWords (a b out : List Bool) : Fin 3 → List Bool :=
  fun k => if k=0 then a else if k=1 then b else out

-- Updating with a more significant bit replaces the last unequal comparison.
def update (a b lt same : Bool) : Bool × Bool :=
  if a = b then (lt,same) else ((!a) && b,false)

def statement : Statement :=
  .pop 0 (fun (_, b, lt, eq, t) a => (a,b,lt,eq,t))
    (.pop 1 (fun (a, _, lt, eq, t) b => (a,b,lt,eq,t))
      (.branch (fun (a,b,_,_,_) => a.isNone && b.isNone)
        (.push 2 (fun (_,_,lt,eq,t) => t.result lt eq) .halt)
        (.load (fun (a,b,lt,eq,t) =>
          let r := update (a.getD false) (b.getD false) lt eq
          (a,b,r.1,r.2,t)) (.goto (fun _ => ())))))

def machine (test : Test) : Turing.FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Registers
  initialState := (none,none,false,true,test)
  m := fun _ => statement

def step : Config → Option Config := Turing.TM2.step (fun _ => statement)

def statementDepth : Statement → Nat
  | .push _ _ tail | .peek _ _ tail | .pop _ _ tail | .load _ tail => 1+statementDepth tail
  | .branch _ yes no => 1+max (statementDepth yes) (statementDepth no)
  | .goto _ | .halt => 1

theorem statement_depth_bound : statementDepth statement ≤ 5 := by decide

private theorem put0 (a b o x : List Bool) :
    Function.update (stackWords a b o) 0 x=stackWords x b o := by
  funext k; fin_cases k <;> simp [stackWords,Function.update]

private theorem put1 (a b o x : List Bool) :
    Function.update (stackWords a b o) 1 x=stackWords a x o := by
  funext k; fin_cases k <;> simp [stackWords,Function.update]

private theorem put2 (a b o x : List Bool) :
    Function.update (stackWords a b o) 2 x=stackWords a b x := by
  funext k; fin_cases k <;> simp [stackWords,Function.update]

private theorem at0 (a b o : List Bool) : stackWords a b o 0 = a := rfl
private theorem at1 (a b o : List Bool) : stackWords a b o 1 = b := rfl
private theorem at2 (a b o : List Bool) : stackWords a b o 2 = o := rfl

private theorem advance (a b out : List Bool) (r s : Option Bool) (lt same : Bool)
    (test : Test) (live : a ≠ [] ∨ b ≠ []) :
    let next := update (a.head?.getD false) (b.head?.getD false) lt same
    step ⟨some (), (r,s,lt,same,test), stackWords a b out⟩ =
      some ⟨some (), (a.head?,b.head?,next.1,next.2,test), stackWords a.tail b.tail out⟩ := by
  cases a <;> cases b <;> simp_all [step,statement,Turing.TM2.step,at0,at1,put0,put1]

private theorem finish (out : List Bool) (r s : Option Bool) (lt same : Bool) (test : Test) :
    step ⟨some (), (r,s,lt,same,test), stackWords [] [] out⟩ =
      some ⟨none, (none,none,lt,same,test), stackWords [] [] (test.result lt same::out)⟩ := by
  simp [step,statement,Turing.TM2.step,at0,at1,at2,put0,put1,put2]

def extend (higher prior : Bool × Bool) : Bool × Bool :=
  if higher.2 then prior else (higher.1,false)

private theorem extend_lift (x y : Bool) (h p : Bool × Bool) :
    extend (compareFinish x y h) p = extend h (update x y p.1 p.2) := by
  rcases h with ⟨hlt,heq⟩
  rcases p with ⟨plt,peq⟩
  cases x <;> cases y <;> cases heq <;> rfl

private theorem extend_start (a b : List Bool) :
    extend (compareBits a b) (false,true) = compareBits a b := by
  have spec := (compareBits_spec a b).1
  have specEq := (compareBits_spec a b).2
  rcases h : compareBits a b with ⟨lt,eq⟩
  cases lt <;> cases eq <;> simp [h,extend] at * <;> omega

inductive Steps : Nat → Config → Config → Prop where
  | refl (cfg) : Steps 0 cfg cfg
  | next {n a b c} : step a = some b → Steps n b c → Steps (n+1) a c

private theorem execution (a b out : List Bool) (r s : Option Bool) (lt same : Bool)
    (test : Test) :
    ∃ ticks registers,
      let result := extend (compareBits a b) (lt,same)
      Steps ticks ⟨some (), (r,s,lt,same,test), stackWords a b out⟩
        ⟨none, registers, stackWords [] [] (test.result result.1 result.2::out)⟩ ∧
      ticks ≤ a.length+b.length+1 := by
  cases a with
  | nil =>
    cases b with
    | nil =>
      refine ⟨1,(none,none,lt,same,test),?_,by simp⟩
      simpa [compareBits,extend] using Steps.next (finish out r s lt same test) (Steps.refl _)
    | cons y ys =>
      let q := update false y lt same
      obtain ⟨ticks,regs,run,fee⟩ := execution [] ys out none (some y) q.1 q.2 test
      refine ⟨ticks+1,regs,?_,by simp at fee ⊢; omega⟩
      simpa only [compareBits,extend_lift,q] using
        Steps.next (advance [] (y::ys) out r s lt same test (.inr (by simp))) run
  | cons x xs =>
    cases b with
    | nil =>
      let q := update x false lt same
      obtain ⟨ticks,regs,run,fee⟩ := execution xs [] out (some x) none q.1 q.2 test
      refine ⟨ticks+1,regs,?_,by simp at fee ⊢; omega⟩
      simpa only [compareBits,extend_lift,q] using
        Steps.next (advance (x::xs) [] out r s lt same test (.inl (by simp))) run
    | cons y ys =>
      let q := update x y lt same
      obtain ⟨ticks,regs,run,fee⟩ := execution xs ys out (some x) (some y) q.1 q.2 test
      refine ⟨ticks+1,regs,?_,by simp at fee ⊢; omega⟩
      simpa only [compareBits,extend_lift,q] using
        Steps.next (advance (x::xs) (y::ys) out r s lt same test (.inl (by simp))) run
termination_by a.length+b.length
decreasing_by all_goals simp_wf; all_goals omega

private theorem Steps.inTime {ticks a b} (run : Steps ticks a b) :
    Nonempty (Turing.EvalsToInTime step a (some b) ticks) := by
  induction run with
  | refl => exact ⟨Turing.EvalsToInTime.refl _ _⟩
  | next hs _ ih =>
    obtain ⟨tail⟩ := ih
    exact ⟨Turing.EvalsToInTime.trans step 1 _ _ _ _ ⟨⟨1,hs⟩,le_rfl⟩ tail⟩

def Test.op : Test → SIM14.BinOp
  | .eq => .eq
  | .lt => .lt
  | .le => .le

theorem compare_input_words (a b : List Bool) (test : Test) :
    ∃ final out,
      Nonempty (Turing.EvalsToInTime (machine test).step
        ⟨some (), (none,none,false,true,test), stackWords a b []⟩
        (some final) (a.length+b.length+1)) ∧
      (machine test).step final = none ∧ final.stk (0 : Fin 3) = [] ∧
      final.stk (1 : Fin 3) = [] ∧ final.stk (2 : Fin 3) = [out] ∧
      decode [out] = evalOp test.op (decode a) (decode b) := by
  obtain ⟨t,regs,run,fee⟩ := execution a b [] none none false true test
  simp only [extend_start] at run
  obtain ⟨trace⟩ := run.inTime
  refine ⟨_, _, ⟨⟨trace.toEvalsTo, trace.steps_le_m.trans fee⟩⟩, rfl, rfl, rfl, rfl, ?_⟩
  cases test
  · exact eq_word_value a b
  · exact lt_word_value a b
  · exact le_word_value a b

private def runFor : Nat → Config → Config
  | 0, cfg => cfg
  | n+1, cfg => (step cfg).elim cfg (runFor n)

private def fixture (a b : List Bool) (op : Test) : Config :=
  runFor 16 ⟨some (), (none,none,false,true,op), stackWords a b []⟩

#guard (fixture [] [false,false] .eq).stk 2 == [true]
#guard (fixture [true,true] [false,false,true] .lt).stk 2 == [true]
#guard (fixture [false,false,true] [true,true] .le).stk 2 == [false]
#guard (step (fixture [] [] .le)).isNone

#print axioms compare_input_words
#print axioms statement_depth_bound
end SmallDiameterColoring.SIM24.ArithmeticCompare
