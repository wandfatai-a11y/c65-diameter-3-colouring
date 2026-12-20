import Round23ArithmeticCatalog
import Mathlib.Computability.TMComputable

namespace SmallDiameterColoring.SIM23.Adder
open SIM16.Binary

inductive Control where
  | add | restore
  deriving DecidableEq, Fintype

abbrev Registers := Option Bool × Option Bool × Bool
abbrev Statement := Turing.TM2.Stmt (fun _ : Fin 4 => Bool) Control Registers
abbrev Config := Turing.TM2.Cfg (fun _ : Fin 4 => Bool) Control Registers

def stackState (a b reverse output : List Bool) : Fin 4 → List Bool :=
  fun k => if k=0 then a else if k=1 then b else if k=2 then reverse else output

def program : Control → Statement
  | .add => .pop 0 (fun (_, b, c) a => (a, b, c))
    (.pop 1 (fun (a, _, c) b => (a, b, c))
      (.branch (fun (a, b, _) => a.isNone && b.isNone)
        (.branch (fun (_, _, c) => c)
          (.push 2 (fun _ => true) (.goto (fun _ => .restore)))
          (.goto (fun _ => .restore)))
        (.push 2 (fun (a, b, c) => sumBit (a.getD false) (b.getD false) c)
          (.load (fun (a, b, c) => (a, b, carryBit (a.getD false) (b.getD false) c))
            (.goto (fun _ => .add))))))
  | .restore => .pop 2 (fun (_, b, c) bit => (bit, b, c))
    (.branch (fun (a, _, _) => a.isNone) .halt
      (.push 3 (fun (a, _, _) => a.getD false) (.goto (fun _ => .restore))))

def machine : Turing.FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ := fun _ => Bool
  Λ := Control
  main := .add
  σ := Registers
  initialState := (none, none, false)
  m := program

def step : Config → Option Config := Turing.TM2.step program

def statementDepth : Statement → Nat
  | .push _ _ tail | .peek _ _ tail | .pop _ _ tail | .load _ tail => 1 + statementDepth tail
  | .branch _ yes no => 1 + max (statementDepth yes) (statementDepth no)
  | .goto _ | .halt => 1

theorem statement_depth_bound (control : Control) : statementDepth (program control) ≤ 6 := by
  cases control <;> decide

inductive Steps : Nat → Config → Config → Prop where
  | refl (cfg) : Steps 0 cfg cfg
  | next {n a b c} : step a = some b → Steps n b c → Steps (n+1) a c

private theorem put0 (a b s o x : List Bool) :
    Function.update (stackState a b s o) 0 x=stackState x b s o := by
  funext k; fin_cases k <;> simp [stackState,Function.update]

private theorem put1 (a b s o x : List Bool) :
    Function.update (stackState a b s o) 1 x=stackState a x s o := by
  funext k; fin_cases k <;> simp [stackState,Function.update]

private theorem put2 (a b s o x : List Bool) :
    Function.update (stackState a b s o) 2 x=stackState a b x o := by
  funext k; fin_cases k <;> simp [stackState,Function.update]

private theorem put3 (a b s o x : List Bool) :
    Function.update (stackState a b s o) 3 x=stackState a b s x := by
  funext k; fin_cases k <;> simp [stackState,Function.update]

private theorem at0 (a b s o : List Bool) : stackState a b s o 0 = a := rfl
private theorem at1 (a b s o : List Bool) : stackState a b s o 1 = b := rfl
private theorem at2 (a b s o : List Bool) : stackState a b s o 2 = s := rfl
private theorem at3 (a b s o : List Bool) : stackState a b s o 3 = o := rfl

private theorem add_nonempty (a b s o : List Bool) (ra rb : Option Bool) (c : Bool)
    (nonempty : a ≠ [] ∨ b ≠ []) :
    let a₀ := a.head?.getD false
    let b₀ := b.head?.getD false
    step ⟨some .add, (ra, rb, c), stackState a b s o⟩ =
      some ⟨some .add, (a.head?,b.head?,carryBit a₀ b₀ c),
        stackState a.tail b.tail (sumBit a₀ b₀ c :: s) o⟩ := by
  cases a <;> cases b <;>
    simp_all [step,program,Turing.TM2.step,at0,at1,at2,put0,put1,put2]

private theorem add_empty (s o : List Bool) (ra rb : Option Bool) (c : Bool) :
    step ⟨some .add, (ra, rb, c), stackState [] [] s o⟩ =
      some ⟨some .restore, (none,none,c), stackState [] [] (if c then true::s else s) o⟩ := by
  cases c <;> simp [step,program,Turing.TM2.step,at0,at1,at2,put0,put1,put2]

private theorem restore (s o : List Bool) (ra rb : Option Bool) (c : Bool) :
    Steps (s.length+1) ⟨some .restore,(ra,rb,c),stackState [] [] s o⟩
      ⟨none,(none,rb,c),stackState [] [] [] (s.reverse++o)⟩ := by
  induction s generalizing o ra with
  | nil =>
    exact Steps.next (by simp [step,program,Turing.TM2.step,at2,put2]) (Steps.refl _)
  | cons x xs ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      using Steps.next (show step ⟨some .restore,(ra,rb,c),stackState [] [] (x::xs) o⟩ =
        some ⟨some .restore,(some x,rb,c),stackState [] [] xs (x::o)⟩ by
          simp [step,program,Turing.TM2.step,at2,at3,put2,put3]) (ih (x::o) (some x))

theorem add_execution (a b s o : List Bool) (ra rb : Option Bool) (c : Bool) :
    ∃ t registers,
      Steps t ⟨some .add,(ra,rb,c),stackState a b s o⟩
        ⟨none,registers,stackState [] [] [] (s.reverse ++ addCarry a b c ++ o)⟩ ∧
      t ≤ 2*(a.length+b.length)+s.length+3 := by
  cases a with
  | nil =>
    cases b with
    | nil =>
      cases c
      · refine ⟨s.length+2,(none,none,false),?_,by simp⟩
        simpa [addCarry] using
          Steps.next (add_empty s o ra rb false) (restore s o none none false)
      · refine ⟨(true::s).length+2,(none,none,true),?_,?_⟩
        · simpa [addCarry,List.reverse_cons,List.append_assoc] using
            Steps.next (add_empty s o ra rb true) (restore (true::s) o none none true)
        · simp
    | cons y ys =>
      obtain ⟨t,regs,run,fee⟩ := add_execution [] ys (sumBit false y c::s) o
        none (some y) (carryBit false y c)
      refine ⟨t+1,regs,?_,by simp at fee ⊢; omega⟩
      simpa [addCarry,List.reverse_cons,List.append_assoc] using
        Steps.next (add_nonempty [] (y::ys) s o ra rb c (.inr (by simp))) run
  | cons x xs =>
    cases b with
    | nil =>
      obtain ⟨t,regs,run,fee⟩ := add_execution xs [] (sumBit x false c::s) o
        (some x) none (carryBit x false c)
      refine ⟨t+1,regs,?_,by simp at fee ⊢; omega⟩
      simpa [addCarry,List.reverse_cons,List.append_assoc] using
        Steps.next (add_nonempty (x::xs) [] s o ra rb c (.inl (by simp))) run
    | cons y ys =>
      obtain ⟨t,regs,run,fee⟩ := add_execution xs ys (sumBit x y c::s) o
        (some x) (some y) (carryBit x y c)
      refine ⟨t+1,regs,?_,by simp at fee ⊢; omega⟩
      simpa [addCarry,List.reverse_cons,List.append_assoc] using
        Steps.next (add_nonempty (x::xs) (y::ys) s o ra rb c (.inl (by simp))) run
termination_by a.length+b.length
decreasing_by all_goals simp_wf; all_goals omega

theorem add_input_words (a b : List Bool) :
    ∃ t regs output,
      Steps t ⟨some .add,(none,none,false),stackState a b [] []⟩
        ⟨none,regs,stackState [] [] [] output⟩ ∧
      decode output = decode a + decode b ∧ t ≤ 2*(a.length+b.length)+3 := by
  obtain ⟨t,regs,run,fee⟩ := add_execution a b [] [] none none false
  exact ⟨t,regs,addBits a b,by simpa [addBits] using run,addBits_value a b,by simpa using fee⟩

private def runFor : Nat → Config → Config
  | 0, cfg => cfg
  | n+1, cfg => (step cfg).elim cfg (runFor n)

private def fixture (a b : Nat) : Config :=
  runFor 40 ⟨some .add,(none,none,false),stackState a.bits b.bits [] []⟩

#guard (fixture 15 1).stk 3 == [false,false,false,false,true]
#guard (step (fixture 15 1)).isNone
#guard (fixture 0 0).stk 3 == []
#print axioms statement_depth_bound
#print axioms add_input_words

end SmallDiameterColoring.SIM23.Adder

