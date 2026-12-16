import SmallDiameterColoring.C65GainFiniteMerge18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 Parameters18

def palettes18 : List Palette :=
  [Equiv.refl _,Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2),(Equiv.swap 1 2).trans (Equiv.swap 0 1)]

theorem palettes_complete18 (h : Palette) : h∈palettes18 := by
  have finite : ∀h : Palette,h∈palettes18 := by decide
  exact finite h

def preferred18 {n : Nat} (I : Instance n) (u v : Fin n) : Palette :=
  ((palettes18.find? (fun h => decide (StrongWitness (I.forbidden u v) h))).getD (Equiv.refl _))

theorem preferred_correct18 {n : Nat} (I : Instance n) : Preferred I (preferred18 I) := by
  intro u v edge
  obtain ⟨_,g,hg⟩ := edge
  cases found : palettes18.find? (fun h => decide (StrongWitness (I.forbidden u v) h)) with
  | none =>
    have bad := (List.find?_eq_none.mp found) g (palettes_complete18 g)
    exact False.elim (bad (decide_eq_true hg))
  | some h =>
    have good := List.find?_some (p:=fun h => decide (StrongWitness (I.forbidden u v) h)) found
    simpa only [preferred18,found,Option.getD_some] using of_decide_eq_true good

inductive Rule18 (n : Nat) where
  | b1 (v : Fin n)
  | path (v : Fin n)
  | b4 (x y : Fin n) (h : Palette)

def rules18 (n : Nat) : List (Rule18 n) :=
  (List.finRange n).map Rule18.b1 ++ (List.finRange n).map Rule18.path ++
  (List.finRange n).flatMap (fun x => (List.finRange n).flatMap (fun y => palettes18.map (Rule18.b4 x y)))

theorem rules_complete18 {n : Nat} (r : Rule18 n) : r∈rules18 n := by
  cases r with
  | b1 v => simp [rules18,List.mem_ofFn]
  | path v => simp [rules18,List.mem_ofFn]
  | b4 x y h =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨x,by simp [List.mem_ofFn],List.mem_flatMap.mpr ⟨y,by simp [List.mem_ofFn],?_⟩⟩
    exact List.mem_map.mpr ⟨h,palettes_complete18 h,rfl⟩

def Eligible18 {n : Nat} (I : Instance n) : Rule18 n → Prop
  | .b1 v => delta18 (mu (encodedState I))≤degreeU (shadowGraph I) (encodedState I) v
  | .path v => I.dom v=Finset.univ ∧ longThreshold18 (mu (encodedState I))≤(pathTargets18 I v).card
  | .b4 x y h => I.dom x=Finset.univ ∧ I.dom y=Finset.univ ∧ x≠y ∧
      longThreshold18 (mu (encodedState I))≤(classTargets I (preferred18 I) x y h).card

instance {n : Nat} (I : Instance n) (r : Rule18 n) : Decidable (Eligible18 I r) := by
  cases r <;> unfold Eligible18 <;> infer_instance

def selectRule18 {n : Nat} (I : Instance n) : Option (Rule18 n) :=
  (rules18 n).find? (fun r => decide (Eligible18 I r))

theorem selectRule_sound18 {n : Nat} (I : Instance n) (r : Rule18 n)
    (found : selectRule18 I=some r) : Eligible18 I r :=
  of_decide_eq_true (List.find?_some (p:=fun r => decide (Eligible18 I r)) found)

theorem selectRule_none18 {n : Nat} (I : Instance n) (none : selectRule18 I=none)
    (r : Rule18 n) : ¬Eligible18 I r := by
  intro eligible
  exact (List.find?_eq_none.mp none) r (rules_complete18 r) (decide_eq_true eligible)

private theorem count_filter_card18 {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    (List.finRange n).countP (fun u => decide (p u))=(Finset.univ.filter p).card := by
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((finRange_nodup n).filter _)]
  congr 1
  ext u
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,Finset.mem_filter,Finset.mem_univ,true_and]
  simp [List.mem_ofFn]

theorem pathTargets_count18 {n : Nat} (I : Instance n) (v : Fin n) :
    destCount (shadowGraph I) (encodedState I) v≤(pathTargets18 I v).card ∧
      dest3Count (shadowGraph I) (encodedState I) v≤(pathTargets18 I v).card := by
  constructor
  · unfold destCount
    rw [count_filter_card18]
    exact Finset.card_le_card (by intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (Finset.mem_filter.mp hu).2⟩)
  · unfold dest3Count
    rw [count_filter_card18]
    exact Finset.card_le_card (by intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Finset.mem_filter.mp hu).2⟩)

theorem selectRule_quiet18 {n : Nat} (I : Instance n) (none : selectRule18 I=none) :
    WeakQuiet18 (shadowGraph I) (encodedState I) := by
  apply class_quiet_weak18 I (preferred18 I)
  · intro v
    have h := selectRule_none18 I none (.b1 v)
    change ¬delta18 _≤_ at h
    omega
  · intro v hv
    have h := selectRule_none18 I none (.path v)
    have full := (encodedState_ternary I v).mp hv
    have low : (pathTargets18 I v).card<longThreshold18 (mu (encodedState I)) := by
      by_contra bad
      exact h ⟨full,by omega⟩
    exact lt_of_le_of_lt (pathTargets_count18 I v).1 low
  · intro v hv
    have h := selectRule_none18 I none (.path v)
    have full := (encodedState_ternary I v).mp hv
    have low : (pathTargets18 I v).card<longThreshold18 (mu (encodedState I)) := by
      by_contra bad
      exact h ⟨full,by omega⟩
    exact lt_of_le_of_lt (pathTargets_count18 I v).2 low
  · intro x y hx hy ne h
    have notEligible := selectRule_none18 I none (.b4 x y h)
    by_contra bad
    exact notEligible ⟨(encodedState_ternary I x).mp hx,(encodedState_ternary I y).mp hy,ne,by omega⟩

end SmallDiameterColoring.D3C65.Gain.Phase18
