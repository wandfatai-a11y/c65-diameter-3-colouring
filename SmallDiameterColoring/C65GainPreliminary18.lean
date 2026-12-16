import SmallDiameterColoring.C65GainBudget18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3

def findB1Gain18 {n : Nat} (I : Instance n) (D : Nat) : Option (Fin n) :=
  (List.finRange n).find? (fun v => decide (D≤degreeU (shadowGraph I) (encodedState I) v))

def b1ChildrenGain18 {n : Nat} (I : Instance n) (v : Fin n) : List (Instance n) :=
  (List.finRange 3).map (child I v)

theorem findB1Gain_sound18 {n : Nat} (I : Instance n) (D : Nat) (v : Fin n)
    (found : findB1Gain18 I D=some v) : D≤degreeU (shadowGraph I) (encodedState I) v := by
  exact of_decide_eq_true (List.find?_some (p:=fun v => decide (D≤degreeU (shadowGraph I) (encodedState I) v)) found)

theorem findB1Gain_none18 {n : Nat} (I : Instance n) (D : Nat)
    (none : findB1Gain18 I D=none) : NoB1 (shadowGraph I) (encodedState I) D := by
  intro v
  have h := (List.find?_eq_none.mp none) v (by simp [List.mem_ofFn])
  have notEligible : ¬D≤degreeU (shadowGraph I) (encodedState I) v := by
    simpa only [decide_eq_true_eq] using h
  omega

theorem b1Gain_progress18 {n : Nat} (I : Instance n) (v : Fin n) (c : Color) (D : Nat)
    (eligible : D≤degreeU (shadowGraph I) (encodedState I) v)
    (survives : rejected (child I v c)=false) :
    (ternarySet (child I v c)).card+D≤(ternarySet I).card := by
  have bound : mu (encodedState (child I v c))+degreeU (shadowGraph I) (encodedState I) v≤mu (encodedState I) := by
    apply count_disjoint
    · intro u hu h
      have ht : Ternary (encodedState (child I v c)) u := of_decide_eq_true h
      exact decide_eq_true (fun a => (encodedState_sem I u a).mpr
        (child_dom_subset I v c u ((encodedState_sem _ u a).mp (ht a))))
    · intro u hu h
      exact decide_eq_true (of_decide_eq_true h : (shadowGraph I).graph.Adj v u ∧ Ternary (encodedState I) u).2
    · intro u hu h
      have ht : Ternary (encodedState (child I v c)) u := of_decide_eq_true h.1
      have ha : (shadowGraph I).graph.Adj v u ∧ Ternary (encodedState I) u := of_decide_eq_true h.2
      obtain ⟨_,g,hg⟩ := (shadowGraph_adj I v u).mp ha.1
      exact closed_no_singleton_ternary (child I v c) (close_spec _).1 v u c
        (child_source_singleton I v c survives) ((encodedState_ternary _ u).mp ht) g
        (by simpa only [child_tables] using hg)
  rw [encodedState_measure,encodedState_measure] at bound
  omega

theorem b1ChildrenGain_coverage18 {n : Nat} (I : Instance n) (v : Fin n) (f : Coloring n) :
    Models I f ↔ ∃J∈b1ChildrenGain18 I v,Models J f := by
  constructor
  · intro h
    exact ⟨child I v (f v),List.mem_map.mpr ⟨f v,by simp [List.mem_ofFn],rfl⟩,
      (child_models I v (f v) f).mpr ⟨h,rfl⟩⟩
  · rintro ⟨J,hj,h⟩
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp hj
    subst J
    exact ((child_models I v c f).mp h).1

-- The same actual propagated-color selector implements both path rules.
def pathTargets18 {n : Nat} (I : Instance n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => Dest (shadowGraph I) (encodedState I) v u ∨ Dest3 (shadowGraph I) (encodedState I) v u)

theorem pathTargets_full18 {n : Nat} (I : Instance n) (v : Fin n) :
    pathTargets18 I v⊆ternarySet I := by
  intro u hu
  have avail := (Finset.mem_filter.mp hu).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,(encodedState_ternary I u).mp ?_⟩
  rcases avail with h|⟨a,b,h⟩
  · exact ((dest_iff _ _ _ _).mp h).choose_spec.2.1
  · exact h.2.2.1

theorem path_branch_contract18 {n : Nat} (I : Instance n) (v : Fin n)
    (hv : I.dom v=Finset.univ) :
    let U := pathTargets18 I v
    let c := chooseColor I v U
    (∀f,Models I f ↔ Models (shortChild I v c) f ∨ Models (child I v c) f) ∧
    (ternarySet (shortChild I v c)).card+1≤(ternarySet I).card ∧
    (rejected (child I v c)=false →
      (ternarySet (child I v c)).card+ceilThird U.card≤(ternarySet I).card) :=
  collective_branch_contract I v hv _ (pathTargets_full18 I v)
    (fun _ h => (Finset.mem_filter.mp h).2)

end SmallDiameterColoring.D3C65.Gain.Phase18
