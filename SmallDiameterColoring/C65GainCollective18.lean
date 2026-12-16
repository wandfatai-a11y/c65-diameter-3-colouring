import SmallDiameterColoring.C65GainPersistence18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3

-- Computable from the three actual propagated children, never from a model.
-- Rejected children serve every target: their long branch is discarded.
def Serves {n : Nat} (I : Instance n) (v : Fin n) (c : Color) (u : Fin n) : Prop :=
  rejected (child I v c)=true ∨ u∉ternarySet (child I v c)
instance {n : Nat} (I : Instance n) (v : Fin n) (c : Color) (u : Fin n) :
    Decidable (Serves I v c u) := by unfold Serves; infer_instance

theorem target_has_color {n : Nat} (I : Instance n) (v u : Fin n)
    (available : Dest (shadowGraph I) (encodedState I) v u ∨
      Dest3 (shadowGraph I) (encodedState I) v u) : ∃c,Serves I v c u := by
  rcases available with two|three
  · obtain ⟨a,path⟩ := (dest_iff _ _ _ _).mp two
    obtain ⟨_,g0,h0⟩ := (shadowGraph_adj I v a).mp path.2.2.2.1
    obtain ⟨_,g1,h1⟩ := (shadowGraph_adj I a u).mp path.2.2.2.2
    exact child_path2_progress I v a u g0 g1 h0 h1 ((encodedState_binary I a).mp path.2.2.1)
  · obtain ⟨a,b,path⟩ := three
    obtain ⟨_,g0,h0⟩ := (shadowGraph_adj I v a).mp path.2.2.2.2.2.1
    obtain ⟨_,g1,h1⟩ := (shadowGraph_adj I a b).mp path.2.2.2.2.2.2.1
    obtain ⟨_,g2,h2⟩ := (shadowGraph_adj I b u).mp path.2.2.2.2.2.2.2
    exact child_path3_progress I v a b u g0 g1 g2 h0 h1 h2
      ((encodedState_binary I a).mp path.2.2.2.1)
      ((encodedState_binary I b).mp path.2.2.2.2.1)

def hitTargets {n : Nat} (I : Instance n) (v : Fin n)
    (targets : Finset (Fin n)) (c : Color) : Finset (Fin n) :=
  targets.filter (Serves I v c)

def chooseColor {n : Nat} (I : Instance n) (v : Fin n)
    (targets : Finset (Fin n)) : Color :=
  if (hitTargets I v targets 0).card≥(hitTargets I v targets 1).card ∧
      (hitTargets I v targets 0).card≥(hitTargets I v targets 2).card then 0
  else if (hitTargets I v targets 1).card≥(hitTargets I v targets 2).card then 1 else 2

theorem targets_covered {n : Nat} (I : Instance n) (v : Fin n)
    (targets : Finset (Fin n))
    (available : ∀u∈targets,Dest (shadowGraph I) (encodedState I) v u ∨ Dest3 (shadowGraph I) (encodedState I) v u) :
    targets.card≤(hitTargets I v targets 0).card+(hitTargets I v targets 1).card+
      (hitTargets I v targets 2).card := by
  have subset : targets⊆hitTargets I v targets 0 ∪
      (hitTargets I v targets 1 ∪ hitTargets I v targets 2) := by
    intro u hu
    obtain ⟨c,hc⟩ := target_has_color I v u (available u hu)
    have member : u∈hitTargets I v targets c := Finset.mem_filter.mpr ⟨hu,hc⟩
    fin_cases c
    · exact Finset.mem_union_left _ member
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ member)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ member)
  have first := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  have rest := Finset.card_union_le (hitTargets I v targets 1) (hitTargets I v targets 2)
  omega

theorem chosen_color_covers_third {n : Nat} (I : Instance n) (v : Fin n)
    (targets : Finset (Fin n)) (available : ∀u∈targets,Dest (shadowGraph I) (encodedState I) v u ∨ Dest3 (shadowGraph I) (encodedState I) v u) :
    targets.card≤3*(hitTargets I v targets (chooseColor I v targets)).card := by
  have cover := targets_covered I v targets available
  unfold chooseColor
  split
  · rename_i h; omega
  · rename_i h
    split <;> omega

theorem served_target_lost {n : Nat} (I : Instance n) (v u : Fin n)
    (c : Color) (served : Serves I v c u) (hr : rejected (child I v c)=false) :
    u∉ternarySet (child I v c) := by
  exact served.resolve_left (by simp [hr])

theorem collective_long_progress {n : Nat} (I : Instance n) (v : Fin n)
    (targets : Finset (Fin n)) (full : targets⊆ternarySet I)
    (available : ∀u∈targets,Dest (shadowGraph I) (encodedState I) v u ∨
      Dest3 (shadowGraph I) (encodedState I) v u)
    (hr : rejected (child I v (chooseColor I v targets))=false) :
    (ternarySet (child I v (chooseColor I v targets))).card+ceilThird targets.card≤
      (ternarySet I).card := by
  let c := chooseColor I v targets
  let hits := hitTargets I v targets c
  have disjoint : Disjoint (ternarySet (child I v c)) hits := by
    apply Finset.disjoint_left.mpr
    intro u hu hh
    exact served_target_lost I v u c (Finset.mem_filter.mp hh).2 hr hu
  have subset : ternarySet (child I v c) ∪ hits ⊆ ternarySet I := by
    intro u hu
    rcases Finset.mem_union.mp hu with current|hit
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Finset.Subset.antisymm (Finset.subset_univ _) ?_⟩
      rw [←(Finset.mem_filter.mp current).2]
      exact child_dom_subset I v c u
    · exact full (Finset.mem_filter.mp hit).1
  have count := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint] at count
  have third := (ceilThird_le_iff targets.card hits.card).mpr
    (chosen_color_covers_third I v targets available)
  exact (Nat.add_le_add_left third _).trans count

theorem collective_branch_contract {n : Nat} (I : Instance n) (v : Fin n)
    (hv : I.dom v=Finset.univ) (targets : Finset (Fin n))
    (full : targets⊆ternarySet I)
    (available : ∀u∈targets,Dest (shadowGraph I) (encodedState I) v u ∨
      Dest3 (shadowGraph I) (encodedState I) v u) :
    let c := chooseColor I v targets
    (∀f,Models I f ↔ Models (shortChild I v c) f ∨ Models (child I v c) f) ∧
    (ternarySet (shortChild I v c)).card+1≤(ternarySet I).card ∧
    (rejected (child I v c)=false →
      (ternarySet (child I v c)).card+ceilThird targets.card≤(ternarySet I).card) := by
  refine ⟨?_,shortChild_progress I v _ hv,fun hr => collective_long_progress I v targets full available hr⟩
  intro f
  rw [child_shortChild_cover]
  exact or_comm

end SmallDiameterColoring.D3C65.Gain.Phase18
