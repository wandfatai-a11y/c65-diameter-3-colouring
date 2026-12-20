import Round23ArithmeticAdder

namespace SmallDiameterColoring.SIM24.ArithmeticMultiply
open SIM16.Binary

inductive Control where
  | choose | add | restoreA | restoreSum | shift | clearA
  deriving DecidableEq, Fintype

abbrev Registers := Option Bool × Option Bool × Bool
abbrev Statement := Turing.TM2.Stmt (fun _ : Fin 5 => Bool) Control Registers
abbrev Config := Turing.TM2.Cfg (fun _ : Fin 5 => Bool) Control Registers

def stackWords (a b acc copy scratch : List Bool) (i : Fin 5) : List Bool :=
  if i=0 then a else if i=1 then b else if i=2 then acc else if i=3 then copy else scratch

private def first (r : Registers) (x : Option Bool) : Registers := (x,r.2.1,r.2.2)
private def second (r : Registers) (x : Option Bool) : Registers := (r.1,x,r.2.2)

private def restoreStatement (src dst : Fin 5) (again next : Control) : Statement :=
  .pop src first (.branch (fun r => r.1.isNone) (.goto (fun _ => next))
    (.push dst (fun r => r.1.getD false) (.goto (fun _ => again))))

def program : Control → Statement
  | .choose => .pop 1 first
    (.branch (fun r => r.1.isNone) (.goto (fun _ => .clearA))
      (.branch (fun r => r.1.getD false)
        (.load (fun r => (r.1,r.2.1,false)) (.goto (fun _ => .add)))
        (.goto (fun _ => .shift))))
  | .add =>
    let advance : Statement := .push 4 (fun (a,b,c) => sumBit (a.getD false) (b.getD false) c)
      (.load (fun (a,b,c) => (a,b,carryBit (a.getD false) (b.getD false) c))
        (.goto (fun _ => .add)))
    .pop 0 first (.pop 2 second
      (.branch (fun (a,b,_) => a.isNone && b.isNone)
        (.branch (fun r => r.2.2) (.push 4 (fun _ => true) (.goto (fun _ => .restoreA)))
          (.goto (fun _ => .restoreA)))
        (.branch (fun r => r.1.isNone) advance (.push 3 (fun r => r.1.getD false) advance))))
  | .restoreA => restoreStatement 3 0 .restoreA .restoreSum
  | .restoreSum => restoreStatement 4 2 .restoreSum .shift
  | .shift => .push 0 (fun _ => false) (.goto (fun _ => .choose))
  | .clearA => .pop 0 first (.branch (fun r => r.1.isNone) .halt (.goto (fun _ => .clearA)))

def machine : Turing.FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 2
  Γ := fun _ => Bool
  Λ := Control
  main := .choose
  σ := Registers
  initialState := (none,none,false)
  m := program

def step : Config → Option Config := Turing.TM2.step program

def statementDepth : Statement → Nat
  | .push _ _ tail | .peek _ _ tail | .pop _ _ tail | .load _ tail => 1+statementDepth tail
  | .branch _ yes no => 1+max (statementDepth yes) (statementDepth no)
  | .goto _ | .halt => 1

theorem statement_depth_bound (c : Control) : statementDepth (program c) ≤ 8 := by
  cases c <;> decide

inductive Steps : Nat → Config → Config → Prop where
  | refl (cfg) : Steps 0 cfg cfg
  | next {n a b c} : step a=some b → Steps n b c → Steps (n+1) a c

private theorem Steps.join {m n a b c} (left : Steps m a b) (right : Steps n b c) :
    Steps (m+n) a c := by
  induction left with
  | refl => simpa using right
  | next hs _ ih =>
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (Steps.next hs (ih right))

private theorem Steps.inTime {ticks a b} (run : Steps ticks a b) :
    Nonempty (Turing.EvalsToInTime step a (some b) ticks) := by
  induction run with
  | refl => exact ⟨Turing.EvalsToInTime.refl _ _⟩
  | next hs _ ih =>
    obtain ⟨tail⟩ := ih
    exact ⟨Turing.EvalsToInTime.trans step 1 _ _ _ _ ⟨⟨1,hs⟩,le_rfl⟩ tail⟩

private theorem at0 (a b c d e : List Bool) : stackWords a b c d e 0 = a := rfl
private theorem at1 (a b c d e : List Bool) : stackWords a b c d e 1 = b := rfl
private theorem at2 (a b c d e : List Bool) : stackWords a b c d e 2 = c := rfl
private theorem at3 (a b c d e : List Bool) : stackWords a b c d e 3 = d := rfl
private theorem at4 (a b c d e : List Bool) : stackWords a b c d e 4 = e := rfl

private theorem put0 (a b c d e x : List Bool) :
    Function.update (stackWords a b c d e) 0 x=stackWords x b c d e := by
  funext k; fin_cases k <;> simp [stackWords,Function.update]
private theorem put1 (a b c d e x : List Bool) :
    Function.update (stackWords a b c d e) 1 x=stackWords a x c d e := by
  funext k; fin_cases k <;> simp [stackWords,Function.update]
private theorem put2 (a b c d e x : List Bool) :
    Function.update (stackWords a b c d e) 2 x=stackWords a b x d e := by
  funext k; fin_cases k <;> simp [stackWords,Function.update]
private theorem put3 (a b c d e x : List Bool) :
    Function.update (stackWords a b c d e) 3 x=stackWords a b c x e := by
  funext k; fin_cases k <;> simp [stackWords,Function.update]
private theorem put4 (a b c d e x : List Bool) :
    Function.update (stackWords a b c d e) 4 x=stackWords a b c d x := by
  funext k; fin_cases k <;> simp [stackWords,Function.update]

private theorem restoreA (a b copy scratch : List Bool) (r : Registers) :
    Steps (copy.length+1) ⟨some .restoreA,r,stackWords a b [] copy scratch⟩
      ⟨some .restoreSum,first r none,stackWords (copy.reverse++a) b [] [] scratch⟩ := by
  induction copy generalizing a r with
  | nil => exact .next (by simp [step,program,restoreStatement,Turing.TM2.step,first,at3,put3]) (.refl _)
  | cons x xs ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,first] using
      Steps.next (show step ⟨some .restoreA,r,stackWords a b [] (x::xs) scratch⟩ =
        some ⟨some .restoreA,first r (some x),stackWords (x::a) b [] xs scratch⟩ by
          simp [step,program,restoreStatement,Turing.TM2.step,first,at0,at3,put0,put3])
        (ih (x::a) (first r (some x)))

private theorem restoreSum (a b acc scratch : List Bool) (r : Registers) :
    Steps (scratch.length+1) ⟨some .restoreSum,r,stackWords a b acc [] scratch⟩
      ⟨some .shift,first r none,stackWords a b (scratch.reverse++acc) [] []⟩ := by
  induction scratch generalizing acc r with
  | nil => exact .next (by simp [step,program,restoreStatement,Turing.TM2.step,first,at4,put4]) (.refl _)
  | cons x xs ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,first] using
      Steps.next (show step ⟨some .restoreSum,r,stackWords a b acc [] (x::xs)⟩ =
        some ⟨some .restoreSum,first r (some x),stackWords a b (x::acc) [] xs⟩ by
          simp [step,program,restoreStatement,Turing.TM2.step,first,at2,at4,put2,put4])
        (ih (x::acc) (first r (some x)))

private theorem add_bit (a b acc copy scratch : List Bool) (r q : Option Bool) (carry : Bool)
    (live : a ≠ [] ∨ acc ≠ []) :
    let a₀ := a.head?.getD false
    let c₀ := acc.head?.getD false
    step ⟨some .add,(r,q,carry),stackWords a b acc copy scratch⟩ =
      some ⟨some .add,(a.head?,acc.head?,carryBit a₀ c₀ carry),
        stackWords a.tail b acc.tail (a.head?.elim copy (·::copy)) (sumBit a₀ c₀ carry::scratch)⟩ := by
  cases a <;> cases acc <;>
    simp_all [step,program,Turing.TM2.step,first,second,at0,at2,at3,at4,put0,put2,put3,put4]

private theorem add_done (b copy scratch : List Bool) (r q : Option Bool) (carry : Bool) :
    step ⟨some .add,(r,q,carry),stackWords [] b [] copy scratch⟩ =
      some ⟨some .restoreA,(none,none,carry),stackWords [] b [] copy
        (if carry then true::scratch else scratch)⟩ := by
  cases carry <;>
    simp [step,program,Turing.TM2.step,first,second,at0,at2,at4,put0,put2,put4]

private theorem add_phase (a b acc copy scratch : List Bool) (r q : Option Bool) (carry : Bool) :
    ∃ t regs,
      Steps t ⟨some .add,(r,q,carry),stackWords a b acc copy scratch⟩
        ⟨some .shift,regs,stackWords (copy.reverse++a) b (scratch.reverse++addCarry a acc carry) [] []⟩ ∧
      t ≤ 3*(a.length+acc.length)+copy.length+scratch.length+4 := by
  cases a with
  | nil =>
    cases acc with
    | nil =>
      let s := if carry then true::scratch else scratch
      let rr : Registers := (none,none,carry)
      let both := (restoreA [] b copy s rr).join (restoreSum (copy.reverse++[]) b [] s (first rr none))
      refine ⟨(copy.length+1)+(s.length+1)+1,(none,none,carry),?_,?_⟩
      · cases carry
        · simpa [s,rr,first,addCarry] using Steps.next (add_done b copy scratch r q false) both
        · simpa [s,rr,first,addCarry,List.reverse_cons,List.append_assoc] using
            Steps.next (add_done b copy scratch r q true) both
      · cases carry <;> simp [s] <;> omega
    | cons y ys =>
      obtain ⟨t,regs,run,fee⟩ := add_phase [] b ys copy (sumBit false y carry::scratch)
        none (some y) (carryBit false y carry)
      refine ⟨t+1,regs,?_,by simp at fee ⊢; omega⟩
      simpa [addCarry,List.reverse_cons,List.append_assoc] using
        Steps.next (add_bit [] b (y::ys) copy scratch r q carry (.inr (by simp))) run
  | cons x xs =>
    cases acc with
    | nil =>
      obtain ⟨t,regs,run,fee⟩ := add_phase xs b [] (x::copy) (sumBit x false carry::scratch)
        (some x) none (carryBit x false carry)
      refine ⟨t+1,regs,?_,by simp at fee ⊢; omega⟩
      simpa [addCarry,List.reverse_cons,List.append_assoc] using
        Steps.next (add_bit (x::xs) b [] copy scratch r q carry (.inl (by simp))) run
    | cons y ys =>
      obtain ⟨t,regs,run,fee⟩ := add_phase xs b ys (x::copy) (sumBit x y carry::scratch)
        (some x) (some y) (carryBit x y carry)
      refine ⟨t+1,regs,?_,by simp at fee ⊢; omega⟩
      simpa [addCarry,List.reverse_cons,List.append_assoc] using
        Steps.next (add_bit (x::xs) b (y::ys) copy scratch r q carry (.inl (by simp))) run
termination_by a.length + acc.length
decreasing_by all_goals simp_wf; all_goals omega

private theorem clearA (a acc : List Bool) (r : Registers) :
    Steps (a.length+1) ⟨some .clearA,r,stackWords a [] acc [] []⟩
      ⟨none,first r none,stackWords [] [] acc [] []⟩ := by
  induction a generalizing r with
  | nil => exact .next (by simp [step,program,Turing.TM2.step,first,at0,put0]) (.refl _)
  | cons x xs ih =>
    simpa only [List.length_cons,first] using
      Steps.next (show step ⟨some .clearA,r,stackWords (x::xs) [] acc [] []⟩ =
        some ⟨some .clearA,first r (some x),stackWords xs [] acc [] []⟩ by
          simp [step,program,Turing.TM2.step,first,at0,put0]) (ih (first r (some x)))

private theorem shift (a b acc : List Bool) (r : Registers) :
    step ⟨some .shift,r,stackWords a b acc [] []⟩ =
      some ⟨some .choose,r,stackWords (false::a) b acc [] []⟩ := by
  simp [step,program,Turing.TM2.step,at0,put0]

def mulLoop (a : List Bool) : List Bool → List Bool → List Bool
  | [],acc => acc
  | bit::b,acc => mulLoop (false::a) b (if bit then addBits a acc else acc)

theorem mulLoop_value (a b acc : List Bool) :
    decode (mulLoop a b acc) = decode a * decode b + decode acc := by
  induction b generalizing a acc with
  | nil => simp [mulLoop,decode_nil]
  | cons bit tail ih =>
    cases bit <;>
      simp [mulLoop,ih,decode_cons,bitValue,addBits_value] <;> ring

private theorem mul_execution (a b acc : List Bool) (r : Registers) (M : Nat)
    (budget : a.length+b.length ≤ M) (accLen : acc.length ≤ a.length+1) :
    ∃ t regs, Steps t ⟨some .choose,r,stackWords a b acc [] []⟩
      ⟨none,regs,stackWords [] [] (mulLoop a b acc) [] []⟩ ∧
      t ≤ (b.length+1)*(10*M+12) := by
  induction b generalizing a acc r with
  | nil =>
    refine ⟨a.length+2,first (first r none) none,?_,by simp at budget ⊢; omega⟩
    exact .next (by simp [step,program,Turing.TM2.step,first,at1,put1]) (clearA a acc (first r none))
  | cons bit b ih =>
    have nextBudget : (false::a).length+b.length ≤ M := by simp at budget ⊢; omega
    cases bit
    · have nextLen : acc.length ≤ (false::a).length+1 := by simp; omega
      obtain ⟨t,regs,run,fee⟩ := ih (false::a) acc (first r (some false)) nextBudget nextLen
      refine ⟨t+2,regs,?_,?_⟩
      · simpa [mulLoop,Nat.add_assoc] using Steps.next
          (show step ⟨some .choose,r,stackWords a (false::b) acc [] []⟩ =
            some ⟨some .shift,first r (some false),stackWords a b acc [] []⟩ by
              simp [step,program,Turing.TM2.step,at1,put1,first])
          (Steps.next (shift a b acc (first r (some false))) run)
      · simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at fee ⊢
        omega
    · have nextLen : (addBits a acc).length ≤ (false::a).length+1 := by
        have h := addCarry_length a acc false
        simp [addBits] at *; omega
      obtain ⟨u,r',add,addFee⟩ := add_phase a b acc [] [] (some true) r.2.1 false
      obtain ⟨t,regs,run,fee⟩ := ih (false::a) (addBits a acc) r' nextBudget nextLen
      refine ⟨u+(t+1)+1,regs,?_,?_⟩
      · have add' : Steps u ⟨some .add,(some true,r.2.1,false),stackWords a b acc [] []⟩
            ⟨some .shift,r',stackWords a b (addBits a acc) [] []⟩ := by
          simpa [addBits] using add
        exact Steps.next (by simp [step,program,Turing.TM2.step,at1,put1,first])
          (add'.join (Steps.next (shift a b (addBits a acc) r') run))
      · simp only [List.length_cons] at budget
        simp only [List.length_nil,Nat.add_zero] at addFee
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at fee ⊢
        omega

/-- A fixed five-stack binary machine for grade-school multiplication. The
output is little-endian and may contain high zero bits. -/
theorem multiply_input_words (a b : List Bool) :
    ∃ final out,
      Nonempty (Turing.EvalsToInTime machine.step
        ⟨some .choose,(none,none,false),stackWords a b [] [] []⟩
        (some final) ((b.length+1)*(10*(a.length+b.length)+12))) ∧
      machine.step final=none ∧ final.stk (0 : Fin 5)=[] ∧ final.stk (1 : Fin 5)=[] ∧
      final.stk (2 : Fin 5)=out ∧ final.stk (3 : Fin 5)=[] ∧ final.stk (4 : Fin 5)=[] ∧
      decode out=decode a*decode b := by
  obtain ⟨t,regs,run,fee⟩ := mul_execution a b [] (none,none,false) _ le_rfl (by simp)
  obtain ⟨trace⟩ := run.inTime
  refine ⟨_,mulLoop a b [],⟨⟨trace.toEvalsTo,trace.steps_le_m.trans fee⟩⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  simp [mulLoop_value,decode_nil]

private def runFor : Nat → Config → Config
  | 0,cfg => cfg
  | n+1,cfg => (step cfg).elim cfg (runFor n)

private def fixture (a b : List Bool) : Config :=
  runFor 300 ⟨some .choose,(none,none,false),stackWords a b [] [] []⟩

#guard decode ((fixture [true,false,true,true] [true,true,true]).stk 2) == 91
#guard decode ((fixture [] [true,true]).stk 2) == 0
#guard decode ((fixture [true,false] [false,true,false]).stk 2) == 2
#guard (fixture [true,true] []).stk 2 == []
#guard (step (fixture [true,true] [true,true])).isNone

#print axioms multiply_input_words
#print axioms statement_depth_bound
end SmallDiameterColoring.SIM24.ArithmeticMultiply
