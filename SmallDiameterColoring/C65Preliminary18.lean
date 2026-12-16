import SmallDiameterColoring.C65Quiet18
import SmallDiameterColoring.D3B4Quotient12

namespace SmallDiameterColoring.D3C65.Preliminary18
open Exec D3 Parameters18

inductive Choice18 (n : Nat) where
  | b1 : Fin n → Choice18 n
  | b2 : Fin n → Choice18 n
  | b3 : Fin n → Choice18 n
  | b4 : Fin n → Fin n → Choice18 n
  deriving DecidableEq

def choices18 (n : Nat) : List (Choice18 n) :=
  (List.finRange n).map Choice18.b1 ++ (List.finRange n).map Choice18.b2 ++
  (List.finRange n).map Choice18.b3 ++
  (List.finRange n).flatMap (fun v => (List.finRange n).map (Choice18.b4 v))

theorem choice_mem18 {n : Nat} (r : Choice18 n) : r∈choices18 n := by
  cases r <;> simp [choices18,List.mem_ofFn]

def Eligible18 {n : Nat} (G : EGraph n) (s : State n) : Choice18 n → Prop
  | .b1 v => delta18 (mu s)≤degreeU G s v
  | .b2 v => Ternary s v ∧ longThreshold18 (mu s)≤destCount G s v
  | .b3 v => Ternary s v ∧ longThreshold18 (mu s)≤dest3Count G s v
  | .b4 v z => Ternary s v ∧ Ternary s z ∧ v≠z ∧
    (if G.graph.Adj v z then delta18 (mu s) else longThreshold18 (mu s))≤b4Count G s v z

instance {n : Nat} (G : EGraph n) (s : State n) (r : Choice18 n) : Decidable (Eligible18 G s r) := by
  cases r <;> unfold Eligible18 <;> infer_instance

def select18 {n : Nat} (G : EGraph n) (s : State n) : Option (Choice18 n) :=
  (choices18 n).find? (fun r => decide (Eligible18 G s r))

theorem no_eligible_iff_quiet18 {n : Nat} (G : EGraph n) (s : State n) :
    (∀r,¬Eligible18 G s r) ↔ QuietOrd18 G s := by
  constructor
  · intro h
    refine ⟨fun v => ?_,fun v hv => ?_,fun v hv => ?_,fun v z hv hz hne => ?_⟩
    · exact Nat.lt_of_not_ge (h (.b1 v))
    · exact Nat.lt_of_not_ge (fun he => h (.b2 v) ⟨hv,he⟩)
    · exact Nat.lt_of_not_ge (fun he => h (.b3 v) ⟨hv,he⟩)
    · exact Nat.lt_of_not_ge (fun he => h (.b4 v z) ⟨hv,hz,hne,he⟩)
  · rintro ⟨h1,h2,h3,h4⟩ r
    cases r with
    | b1 v => exact Nat.not_le.mpr (h1 v)
    | b2 v => rintro ⟨hv,he⟩; exact (Nat.not_le.mpr (h2 v hv)) he
    | b3 v => rintro ⟨hv,he⟩; exact (Nat.not_le.mpr (h3 v hv)) he
    | b4 v z => rintro ⟨hv,hz,hne,he⟩; exact (Nat.not_le.mpr (h4 v z hv hz hne)) he

theorem select_none_iff18 {n : Nat} (G : EGraph n) (s : State n) :
    select18 G s=none ↔ quietCheck18 G s=true := by
  rw [quietCheck18_correct,←no_eligible_iff_quiet18]
  constructor
  · intro h r he
    exact (List.find?_eq_none.mp h r (choice_mem18 r)) (decide_eq_true he)
  · intro h
    apply List.find?_eq_none.mpr
    intro r _hr he
    exact h r (of_decide_eq_true he)

theorem select_some_eligible18 {n : Nat} (G : EGraph n) (s : State n) (r : Choice18 n)
    (selected : select18 G s=some r) : Eligible18 G s r := by
  have h := List.find?_some selected
  exact of_decide_eq_true h

theorem nonquiet_selects18 {n : Nat} (G : EGraph n) (s : State n)
    (h : quietCheck18 G s=false) : ∃r,select18 G s=some r ∧ Eligible18 G s r := by
  cases he : select18 G s with
  | none => have := (select_none_iff18 G s).mp he; simp [h] at this
  | some r => exact ⟨r,rfl,select_some_eligible18 G s r he⟩

end SmallDiameterColoring.D3C65.Preliminary18
