import Round23ArithmeticAdder

namespace SmallDiameterColoring.SIM24.ArithmeticSubtract
open SIM16.Binary
open SIM23.Adder (stackState)

inductive Control where
  | scan | trim | emit | discard
  deriving DecidableEq, Fintype

abbrev Registers := Option Bool × Option Bool × Bool
abbrev Statement := Turing.TM2.Stmt (fun _ : Fin 4 => Bool) Control Registers
abbrev Config := Turing.TM2.Cfg (fun _ : Fin 4 => Bool) Control Registers

def program : Control → Statement
  | .scan => .pop 0 (fun (_, b, c) a => (a,b,c))
    (.pop 1 (fun (a, _, c) b => (a,b,c))
      (.branch (fun (a,b,_) => a.isNone && b.isNone)
        (.goto (fun (_,_,c) => if c then .discard else .trim))
        (.push 2 (fun (a,b,c) => sumBit (a.getD false) (b.getD false) c)
          (.load (fun (a,b,c) => (a,b,borrowBit (a.getD false) (b.getD false) c))
            (.goto (fun _ => .scan))))))
  | .trim => .pop 2 (fun (_,b,c) a => (a,b,c))
    (.branch (fun (a,_,_) => a.isNone) .halt
      (.branch (fun (a,_,_) => a.getD false) (.push 3 (fun _ => true) (.goto (fun _ => .emit)))
        (.goto (fun _ => .trim))))
  | .emit => .pop 2 (fun (_,b,c) a => (a,b,c))
    (.branch (fun (a,_,_) => a.isNone) .halt
      (.push 3 (fun (a,_,_) => a.getD false) (.goto (fun _ => .emit))))
  | .discard => .pop 2 (fun (_,b,c) a => (a,b,c))
    (.branch (fun (a,_,_) => a.isNone) .halt (.goto (fun _ => .discard)))

def machine : Turing.FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ := fun _ => Bool
  Λ := Control
  main := .scan
  σ := Registers
  initialState := (none,none,false)
  m := program

def step : Config → Option Config := Turing.TM2.step program

def statementDepth : Statement → Nat
  | .push _ _ tail | .peek _ _ tail | .pop _ _ tail | .load _ tail => 1+statementDepth tail
  | .branch _ yes no => 1+max (statementDepth yes) (statementDepth no)
  | .goto _ | .halt => 1

theorem statement_depth_bound (c : Control) : statementDepth (program c) ≤ 6 := by
  cases c <;> decide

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

private theorem scan_bit (a b s o : List Bool) (r q : Option Bool) (c : Bool)
    (live : a ≠ [] ∨ b ≠ []) :
    let a₀ := a.head?.getD false
    let b₀ := b.head?.getD false
    step ⟨some .scan,(r,q,c),stackState a b s o⟩ =
      some ⟨some .scan,(a.head?,b.head?,borrowBit a₀ b₀ c),
        stackState a.tail b.tail (sumBit a₀ b₀ c::s) o⟩ := by
  cases a <;> cases b <;> simp_all [step,program,Turing.TM2.step,at0,at1,at2,put0,put1,put2]

private theorem scan_done (s o : List Bool) (r q : Option Bool) (c : Bool) :
    step ⟨some .scan,(r,q,c),stackState [] [] s o⟩ =
      some ⟨some (if c then .discard else .trim),(none,none,c),stackState [] [] s o⟩ := by
  simp [step,program,Turing.TM2.step,at0,at1,put0,put1]

private theorem emit (s o : List Bool) (r q : Option Bool) (c : Bool) :
    Steps (s.length+1) ⟨some .emit,(r,q,c),stackState [] [] s o⟩
      ⟨none,(none,q,c),stackState [] [] [] (s.reverse++o)⟩ := by
  induction s generalizing o r with
  | nil =>
    exact Steps.next (by simp [step,program,Turing.TM2.step,at2,put2]) (Steps.refl _)
  | cons x xs ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using
      Steps.next (show step ⟨some .emit,(r,q,c),stackState [] [] (x::xs) o⟩ =
        some ⟨some .emit,(some x,q,c),stackState [] [] xs (x::o)⟩ by
          simp [step,program,Turing.TM2.step,at2,at3,put2,put3]) (ih (x::o) (some x))

private theorem discard (s o : List Bool) (r q : Option Bool) (c : Bool) :
    Steps (s.length+1) ⟨some .discard,(r,q,c),stackState [] [] s o⟩
      ⟨none,(none,q,c),stackState [] [] [] o⟩ := by
  induction s generalizing r with
  | nil =>
    exact Steps.next (by simp [step,program,Turing.TM2.step,at2,put2]) (Steps.refl _)
  | cons x xs ih =>
    exact Steps.next (show step ⟨some .discard,(r,q,c),stackState [] [] (x::xs) o⟩ =
      some ⟨some .discard,(some x,q,c),stackState [] [] xs o⟩ by
        simp [step,program,Turing.TM2.step,at2,put2]) (ih (some x))

private theorem normalize_append_false (xs : List Bool) :
    normalizeBits16 (xs++[false]) = normalizeBits16 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [normalizeBits16,ih]

private theorem normalize_append_true (xs : List Bool) :
    normalizeBits16 (xs++[true]) = xs++[true] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, normalizeBits16, ih]
    cases xs <;> rfl

private theorem trim (s o : List Bool) (r q : Option Bool) (c : Bool) :
    Steps (s.length+1) ⟨some .trim,(r,q,c),stackState [] [] s o⟩
      ⟨none,(none,q,c),stackState [] [] [] (normalizeBits16 s.reverse++o)⟩ := by
  induction s generalizing r with
  | nil =>
    exact Steps.next (by simp [step,program,Turing.TM2.step,at2,put2,normalizeBits16]) (Steps.refl _)
  | cons x xs ih =>
    cases x
    · simpa only [List.length_cons,List.reverse_cons,normalize_append_false] using
        Steps.next (show step ⟨some .trim,(r,q,c),stackState [] [] (false::xs) o⟩ =
          some ⟨some .trim,(some false,q,c),stackState [] [] xs o⟩ by
            simp [step,program,Turing.TM2.step,at2,put2]) (ih (some false))
    · simpa only [List.length_cons,List.reverse_cons,normalize_append_true,List.append_assoc,
        List.singleton_append] using
        Steps.next (show step ⟨some .trim,(r,q,c),stackState [] [] (true::xs) o⟩ =
          some ⟨some .emit,(some true,q,c),stackState [] [] xs (true::o)⟩ by
            simp [step,program,Turing.TM2.step,at2,at3,put2,put3]) (emit xs (true::o) (some true) q c)

private theorem execution (a b s o : List Bool) (r q : Option Bool) (c : Bool) :
    ∃ ticks regs,
      let result := subtractRaw a b c
      let output := if result.2 then o else normalizeBits16 (s.reverse++result.1)++o
      Steps ticks ⟨some .scan,(r,q,c),stackState a b s o⟩
        ⟨none,regs,stackState [] [] [] output⟩ ∧ ticks ≤ 2*(a.length+b.length)+s.length+2 := by
  cases a with
  | nil =>
    cases b with
    | nil =>
      cases c
      · refine ⟨s.length+2,(none,none,false),?_,by simp⟩
        simpa [subtractRaw] using Steps.next (scan_done s o r q false) (trim s o none none false)
      · refine ⟨s.length+2,(none,none,true),?_,by simp⟩
        simpa [subtractRaw] using Steps.next (scan_done s o r q true) (discard s o none none true)
    | cons y ys =>
      obtain ⟨t,regs,run,fee⟩ := execution [] ys (sumBit false y c::s) o
        none (some y) (borrowBit false y c)
      refine ⟨t+1,regs,?_,by simp at fee ⊢; omega⟩
      simpa [subtractRaw,List.reverse_cons,List.append_assoc] using
        Steps.next (scan_bit [] (y::ys) s o r q c (.inr (by simp))) run
  | cons x xs =>
    cases b with
    | nil =>
      obtain ⟨t,regs,run,fee⟩ := execution xs [] (sumBit x false c::s) o
        (some x) none (borrowBit x false c)
      refine ⟨t+1,regs,?_,by simp at fee ⊢; omega⟩
      simpa [subtractRaw,List.reverse_cons,List.append_assoc] using
        Steps.next (scan_bit (x::xs) [] s o r q c (.inl (by simp))) run
    | cons y ys =>
      obtain ⟨t,regs,run,fee⟩ := execution xs ys (sumBit x y c::s) o
        (some x) (some y) (borrowBit x y c)
      refine ⟨t+1,regs,?_,by simp at fee ⊢; omega⟩
      simpa [subtractRaw,List.reverse_cons,List.append_assoc] using
        Steps.next (scan_bit (x::xs) (y::ys) s o r q c (.inl (by simp))) run
termination_by a.length+b.length
decreasing_by all_goals simp_wf; all_goals omega

private theorem Steps.inTime {ticks a b} (run : Steps ticks a b) :
    Nonempty (Turing.EvalsToInTime step a (some b) ticks) := by
  induction run with
  | refl => exact ⟨Turing.EvalsToInTime.refl _ _⟩
  | next hs _ ih =>
    obtain ⟨tail⟩ := ih
    exact ⟨Turing.EvalsToInTime.trans step 1 _ _ _ _ ⟨⟨1,hs⟩,le_rfl⟩ tail⟩

theorem subtract_input_words (a b : List Bool) :
    ∃ final,
      Nonempty (Turing.EvalsToInTime machine.step
        ⟨some .scan,(none,none,false),stackState a b [] []⟩
        (some final) (2*(a.length+b.length)+2)) ∧
      machine.step final = none ∧ final.stk (0 : Fin 4) = [] ∧ final.stk (1 : Fin 4) = [] ∧
      final.stk (2 : Fin 4) = [] ∧ final.stk (3 : Fin 4) = (decode a-decode b).bits := by
  obtain ⟨t,regs,run,fee⟩ := execution a b [] [] none none false
  simp only [List.reverse_nil,List.nil_append,List.append_nil,List.length_nil,Nat.add_zero] at run fee
  have outputEq : (if (subtractRaw a b false).2 then [] else normalizeBits16 (subtractRaw a b false).1) =
      (decode a-decode b).bits := by
    rw [←subBits_value a b,←normalize_bits16]
    unfold subBits
    cases h : (subtractRaw a b false).2 <;> simp [h,normalizeBits16]
  rw [outputEq] at run
  obtain ⟨trace⟩ := run.inTime
  exact ⟨_,⟨⟨trace.toEvalsTo,trace.steps_le_m.trans fee⟩⟩,rfl,rfl,rfl,rfl,rfl⟩

/-- Normalize a little-endian word by running the same finite subtractor with
an empty second operand. The output is the canonical word, including empty zero. -/
theorem normalize_input_word (a : List Bool) :
    ∃ final,
      Nonempty (Turing.EvalsToInTime machine.step
        ⟨some .scan,(none,none,false),stackState a [] [] []⟩
        (some final) (2*a.length+2)) ∧
      machine.step final = none ∧ final.stk (0 : Fin 4) = [] ∧ final.stk (1 : Fin 4) = [] ∧
      final.stk (2 : Fin 4) = [] ∧ final.stk (3 : Fin 4) = (decode a).bits := by
  simpa only [List.length_nil,Nat.add_zero,decode_nil,Nat.sub_zero] using subtract_input_words a []

private def runFor : Nat → Config → Config
  | 0, cfg => cfg
  | n+1, cfg => (step cfg).elim cfg (runFor n)

private def fixture (a b : List Bool) : Config :=
  runFor 30 ⟨some .scan,(none,none,false),stackState a b [] []⟩

#guard (fixture [false,false,true] [true,true]).stk 3 == [true]
#guard (fixture [true] [false,true]).stk 3 == []
#guard (fixture [true,false] [true]).stk 3 == []
#guard (fixture [] []).stk 3 == []
#guard (step (fixture [true] [false,true])).isNone

#print axioms subtract_input_words
#print axioms normalize_input_word
#print axioms statement_depth_bound
end SmallDiameterColoring.SIM24.ArithmeticSubtract
