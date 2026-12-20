import Round23IO
import Round23Trace

namespace SmallDiameterColoring.SIM24.Emit
open SIM14 (Value)
open SIM16.BinaryInput (valueBits)
open SIM23 (Counted writeColor colorStream)
open D3C65.Reconstruction20 (colorWords20 coloringWords20)

inductive Label
  | start | scan | restore | done | fail
  deriving DecidableEq, Fintype, Repr

abbrev Stmt := Turing.TM2.Stmt (fun _ : Fin 3 => Bool) Label (Option Bool)
abbrev Cfg := Turing.TM2.Cfg (fun _ : Fin 3 => Bool) Label (Option Bool)

def go (c : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => c))
def put (k : Fin 3) (b : Bool) (cont : Stmt) : Stmt := .push k (fun _ => b) cont
def get (k : Fin 3) (empty zero one : Stmt) : Stmt :=
  .pop k (fun _ b => b)
    (.branch Option.isNone empty (.branch (fun b => b.getD false) one zero))

-- Each use in program matches a literal of length at most three.
def expect : List Bool → Stmt → Stmt
  | [], cont => cont
  | false::bs, cont => get 0 (go .fail) (expect bs cont) (go .fail)
  | true::bs, cont => get 0 (go .fail) (go .fail) (expect bs cont)

def color (hi lo : Bool) : Stmt := put 1 hi (put 1 lo (go .scan))

def readAtom : Stmt :=
  expect [false,true] (get 0 (go .fail) (color false false)
    (get 0 (go .fail) (expect [true,true,false] (color false true))
      (expect [false] (color true false))))

def program : Label → Stmt
  | .start => get 0 (go .fail) (expect [false] (put 2 false (go .done))) (put 1 true (go .scan))
  | .scan => get 0 (go .fail) (expect [false,false,false] (go .restore)) readAtom
  | .restore => get 1 (go .done) (put 2 false (go .restore)) (put 2 true (go .restore))
  | .done | .fail => .halt

def depth : Stmt → Nat
  | .push _ _ p | .pop _ _ p | .peek _ _ p | .load _ p => 1+depth p
  | .branch _ p q => 1+max (depth p) (depth q)
  | .goto _ | .halt => 1

theorem statement_bound (c : Label) : depth (program c) ≤ 32 := by
  cases c <;> decide

def machine : Turing.FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := fun _ => Bool
  Λ := Label
  main := .start
  σ := Option Bool
  initialState := none
  m := program

def step := Turing.TM2.step program

def banks (i r o : List Bool) (k : Fin 3) : List Bool :=
  if k=0 then i else if k=1 then r else o

def cfg (c : Label) (i r o : List Bool) : Cfg := ⟨some c,none,banks i r o⟩
def stopped (o : List Bool) : Cfg := ⟨none, none, banks [] [] o⟩

private theorem upd0 (i r o a : List Bool) :
    Function.update (banks i r o) 0 a = banks a r o := by
  funext k; fin_cases k <;> simp [banks]
private theorem upd1 (i r o a : List Bool) :
    Function.update (banks i r o) 1 a = banks i a o := by
  funext k; fin_cases k <;> simp [banks]
private theorem upd2 (i r o a : List Bool) :
    Function.update (banks i r o) 2 a = banks i r a := by
  funext k; fin_cases k <;> simp [banks]

macro "emit_step" : tactic => `(tactic|
  simp [step,cfg,stopped,program,go,put,get,expect,readAtom,color,banks,upd0,upd1,upd2,
    Turing.TM2.step,Turing.TM2.stepAux])

abbrev Steps := Counted (fun a b : Cfg => step a = some b)

private theorem single {a b : Cfg} (h : step a = some b) : Steps 1 a b :=
  .next h (.zero _)

private theorem real_trace {a b : Cfg} {n : Nat} (r : Steps n a b) :
    Nonempty (Turing.EvalsToInTime step a (some b) n) := by
  induction r with
  | zero => exact ⟨Turing.EvalsToInTime.refl _ _⟩
  | next h _ ih =>
    obtain ⟨tail⟩ := ih
    exact ⟨Turing.EvalsToInTime.trans step 1 _ _ _ _ ⟨⟨1,h⟩,le_rfl⟩ tail⟩

private theorem color_step (c : Nat) (hc : c ≤ 2) (tail acc : List Bool) :
    Steps 1 (cfg .scan (true::(valueBits (.nat c)++tail)) acc [])
      (cfg .scan tail ((writeColor c []).reverse++acc) []) := by
  have bits_one : (1 : Nat).bits = [true] := by simpa using Nat.bit1_bits 0
  have bits_two : (2 : Nat).bits = [false,true] := by
    change (2*1 : Nat).bits = _
    rw [Nat.bit0_bits _ (by decide),bits_one]
  interval_cases c
  all_goals
    first | exact single (by rfl) |
      exact single (by simp [valueBits,bits_one,bits_two,writeColor,BinaryEquality10.frame]; emit_step)

private theorem scan (colors : List Nat) (valid : ∀ c ∈ colors, c ≤ 2) (acc : List Bool) :
    Steps (colors.length+1)
      (cfg .scan (valueBits (colorWords20 colors)++[false,false]) acc [])
      (cfg .restore [] ((colorStream colors).reverse++acc) []) := by
  induction colors generalizing acc with
  | nil =>
    change Steps 1 (cfg .scan [false,false,false,false] acc []) (cfg .restore [] acc [])
    exact single (by emit_step)
  | cons c cs ih =>
    have a := color_step c (valid c (by simp))
      (valueBits (colorWords20 cs)++[false,false]) acc
    have b := ih (fun k hk => valid k (by simp [hk])) ((writeColor c []).reverse++acc)
    have all := a.compose b
    have time : 1+(cs.length+1) = (c::cs).length+1 := by simp; omega
    rw [time] at all
    simpa [colorWords20,SIM14.listVal,valueBits,colorStream,writeColor,List.append_assoc] using all

private theorem restore (acc out : List Bool) :
    Steps (acc.length+1) (cfg .restore [] acc out) (cfg .done [] [] (acc.reverse++out)) := by
  induction acc generalizing out with
  | nil => exact single (by emit_step)
  | cons b bs ih =>
    have a : Steps 1 (cfg .restore [] (b::bs) out) (cfg .restore [] bs (b::out)) :=
      single (by cases b <;> emit_step)
    have all := a.compose (ih (b::out))
    have time : 1+(bs.length+1) = (b::bs).length+1 := by simp; omega
    rw [time] at all
    simpa [List.append_assoc] using all

def answerValue : Option (List Nat) → Value
  | none => .nil
  | some cs => .pair (colorWords20 cs) .nil

def emitted : Option (List Nat) → List Bool
  | none => [false]
  | some cs => true::colorStream cs

def count (ans : Option (List Nat)) : Nat := (ans.getD []).length

private theorem start_eq (input : List Bool) : Turing.initList machine input = cfg .start input [] [] := by
  have same : (Turing.initList machine input).stk = banks input [] [] := by
    funext k
    change Fin 3 at k
    fin_cases k <;> rfl
  exact congrArg (fun stk => (⟨some .start,none,stk⟩ : Cfg)) same

private theorem stop_eq (output : List Bool) : Turing.haltList machine output = stopped output := by
  have same : (Turing.haltList machine output).stk = banks [] [] output := by
    funext k
    change Fin 3 at k
    fin_cases k <;> rfl
  exact congrArg (fun stk => (⟨none,none,stk⟩ : Cfg)) same

/-- A finite execution from an already materialized answer *on a tape*.
    Its input is a valueBits word, not a heap reference. -/
theorem emit_answer (ans : Option (List Nat)) (legal : ∀ c ∈ ans.getD [], c ≤ 2) :
    Nonempty (Turing.TM2OutputsInTime machine (valueBits (answerValue ans))
      (some (emitted ans)) (3*count ans+5)) := by
  have run : ∃ t, Steps t (cfg .start (valueBits (answerValue ans)) [] [])
      (stopped (emitted ans)) ∧ t ≤ 3*count ans+5 := by
    cases ans with
    | none =>
      have a : Steps 1 (cfg .start [false,false] [] []) (cfg .done [] [] [false]) :=
        single (by emit_step)
      have b : Steps 1 (cfg .done [] [] [false]) (stopped [false]) := single (by emit_step)
      exact ⟨2,a.compose b,by decide⟩
    | some cs =>
      have a : Steps 1 (cfg .start (valueBits (answerValue (some cs))) [] [])
          (cfg .scan (valueBits (colorWords20 cs)++[false,false]) [true] []) := by
        change Steps 1 (cfg .start (true::(valueBits (colorWords20 cs)++[false,false])) [] []) _
        exact single (by emit_step)
      have b := scan cs legal [true]
      have c := restore ((colorStream cs).reverse++[true]) []
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.singleton_append,List.reverse_reverse,List.append_nil] at c
      have d : Steps 1 (cfg .done [] [] (true::colorStream cs)) (stopped (true::colorStream cs)) :=
        single (by emit_step)
      refine ⟨_,a.compose (b.compose (c.compose d)),?_⟩
      simp only [count,Option.getD_some,List.length_append,List.length_singleton,
        List.length_reverse,SIM23.colorStream_length]
      omega
  obtain ⟨t,r,bound⟩ := run
  obtain ⟨run⟩ := real_trace r
  have witness : Turing.EvalsToInTime step (cfg .start (valueBits (answerValue ans)) [] [])
      (some (stopped (emitted ans))) (3*count ans+5) :=
    ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩
  change Nonempty (Turing.EvalsToInTime step (Turing.initList machine _)
    (some (Turing.haltList machine _)) _)
  rw [start_eq,stop_eq]
  exact ⟨witness⟩

open CommonMemory14 D3C65.OrdinaryControl20

theorem emit_reconstructed_ordinary {n : Nat} (ans : Option (Coloring n))
    {h : Heap} {root : Nat} (rep : Represents h root (answerVal20 ans)) :
    ∃ word, SIM23.readAnswer h n root = some word ∧
      Nonempty (Turing.TM2OutputsInTime machine (valueBits (answerVal20 ans))
        (some word) (3*n+5)) := by
  obtain ⟨word,sound,_,exactWord⟩ := SIM23.ordinary_output_serialized ans rep
  refine ⟨word,sound,?_⟩
  rw [exactWord]
  cases ans with
  | none =>
    obtain ⟨run⟩ := emit_answer none (by simp)
    exact ⟨⟨run.toEvalsTo,run.steps_le_m.trans (by simp [count])⟩⟩
  | some f =>
    have good : ∀ c ∈ coloringWords20 f, c ≤ 2 := by
      intro c hc
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
      have := (f v).isLt
      omega
    have size : (coloringWords20 f).length = n := by simp [coloringWords20]
    simpa only [count,Option.getD_some,size] using
      emit_answer (some (coloringWords20 f)) good

theorem emit_reconstructed_gain {n : Nat} (ans : Option (Coloring n))
    {h : Heap} {root : Nat} (rep : Represents h root (D3C65.Gain.Control21.answerVal21 ans)) :
    ∃ word, SIM23.readAnswer h n root = some word ∧
      Nonempty (Turing.TM2OutputsInTime machine
        (valueBits (D3C65.Gain.Control21.answerVal21 ans)) (some word) (3*n+5)) := by
  have same : D3C65.Gain.Control21.answerVal21 ans = answerVal20 ans := by cases ans <;> rfl
  rw [same] at rep ⊢
  exact emit_reconstructed_ordinary ans rep

#print axioms statement_bound
#print axioms emit_answer
#print axioms emit_reconstructed_ordinary
#print axioms emit_reconstructed_gain
end SmallDiameterColoring.SIM24.Emit
