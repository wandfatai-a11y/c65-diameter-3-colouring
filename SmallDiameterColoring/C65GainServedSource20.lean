import SmallDiameterColoring.C65GainOtherChildrenRAM20
import SmallDiameterColoring.SampleUnionProgram15
import SmallDiameterColoring.B2Selection15

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gainServed20 {n : Nat} (J : Flat19 n) (u : Fin n) : Bool :=
  rejected (decode19 J)|| !(ternaryC J.domains u).1
def gainServedTargets20 {n : Nat} (J : Flat19 n) (targets : List (Fin n)) : List (Fin n) :=
  targets.filter (gainServed20 J)
def gainHitCount20 {n : Nat} (J : Flat19 n) (targets : List (Fin n)) : Nat :=
  (gainServedTargets20 J targets).length

theorem gain_served_spec20 {n : Nat} (J : Flat19 n) (u : Fin n) :
    gainServed20 J u=decide (rejected (decode19 J)=true ∨ u∉ternarySet (decode19 J)) := by
  have full : Ternary J.domains u ↔ (decode19 J).dom u=Finset.univ :=
    (gain_ternary_source20 J u).trans (encodedState_ternary _ _)
  apply Bool.eq_iff_iff.mpr
  simp only [gainServed20,Bool.or_eq_true,Bool.not_eq_true',ternaryC_result,decide_eq_true_eq,
    decide_eq_false_iff_not,ternarySet,Finset.mem_filter,Finset.mem_univ,true_and,full]

theorem gain_hit_count_source20 {n : Nat} (s : Flat19 n) (v : Fin n) (c : Color)
    (targets : List (Fin n)) (unique : targets.Nodup) :
    gainHitCount20 (childC19 s v c).1 targets=
      (Phase18.hitTargets (decode19 s) v targets.toFinset c).card := by
  unfold gainHitCount20 gainServedTargets20
  rw [←List.toFinset_card_of_nodup (unique.filter _)]
  congr 1
  ext u
  simp only [List.mem_toFinset,List.mem_filter,Phase18.hitTargets,Finset.mem_filter,
    gain_served_spec20,decide_eq_true_eq,Phase18.Serves,child_source19]

theorem gain_targets_length20 {n : Nat} (targets : List (Fin n)) (unique : targets.Nodup) : targets.length≤n := by
  rw [←List.toFinset_card_of_nodup unique]
  exact (Finset.card_le_card (Finset.subset_univ targets.toFinset)).trans (by simp)

end SmallDiameterColoring.D3C65.Gain.Physical20
