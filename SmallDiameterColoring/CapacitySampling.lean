import SmallDiameterColoring.WeightedSampling
import SmallDiameterColoring.Dichotomy

namespace SmallDiameterColoring
namespace Sampling

def usefulPairs {n : Nat} (ps : Capacity.Pairs n) (useful : List (Fin n)) : Capacity.Pairs n :=
  ps.filter fun p => decide (p.1 ∈ useful)

def usefulWeight {n : Nat} (ps : Capacity.Pairs n) (useful : List (Fin n)) (z : Fin n) : Nat :=
  Capacity.load (usefulPairs ps useful) z

theorem usefulWeight_le_load {n : Nat} (ps : Capacity.Pairs n) (useful : List (Fin n)) (z : Fin n) :
    usefulWeight ps useful z ≤ Capacity.load ps z := by
  induction ps with
  | nil => simp [usefulWeight,usefulPairs,Capacity.load]
  | cons p ps ih =>
    by_cases hp : p.1 ∈ useful
    · simpa [usefulWeight,usefulPairs,List.filter_cons,hp,Capacity.load_cons] using
        Nat.add_le_add_right ih (if p.2 = z then 1 else 0)
    · simp only [usefulWeight,usefulPairs,List.filter_cons,hp,decide_false,Bool.false_eq_true,ite_false]
      rw [Capacity.load_cons]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem actual_weight_bound {n : Nat} (edge : Fin n → Fin n → Bool)
    (anchors origins useful : List (Fin n)) (D : Nat) (z : Fin n) :
    usefulWeight (Capacity.greedy edge anchors D origins) useful z ≤ D :=
  Nat.le_trans (usefulWeight_le_load _ _ _) (Capacity.greedy_capacity edge anchors origins D z)

theorem sumLoads_exact {n : Nat} (anchors : List (Fin n)) (ps : Capacity.Pairs n)
    (ha : anchors.Nodup) (hp : ∀ p ∈ ps, p.2 ∈ anchors) :
    Capacity.sumLoads anchors ps = ps.length := by
  induction ps with
  | nil => exact Nat.eq_zero_of_le_zero (Capacity.sumLoads_le anchors [] ha)
  | cons p ps ih =>
    have ht := ih (by intro q hq; exact hp q (by simp [hq]))
    have hc := Capacity.count_nodup_le_one anchors p.2 ha
    have hpos : 0 < anchors.countP (fun z => decide (p.2 = z)) :=
      List.countP_pos_iff.mpr ⟨p.2,hp p (by simp),by simp⟩
    rw [Capacity.sumLoads_cons,ht]
    simp only [List.length_cons]
    omega

theorem usefulPairs_length {n : Nat} (ps : Capacity.Pairs n) (useful : List (Fin n))
    (hps : (ps.map Prod.fst).Nodup) (hu : useful.Nodup) :
    (usefulPairs ps useful).length = (Exec.assignedUseful useful ps).length := by
  have hsub : List.Sublist ((usefulPairs ps useful).map Prod.fst) (ps.map Prod.fst) :=
    List.Sublist.map _ List.filter_sublist
  have hnd := hsub.nodup hps
  have hperm := nodup_perm ((usefulPairs ps useful).map Prod.fst) (Exec.assignedUseful useful ps)
    hnd (hu.filter _) (by
      intro u
      constructor
      · intro hm
        obtain ⟨p,hp,hpu⟩ := List.mem_map.mp hm
        have hh := List.mem_filter.mp hp
        apply List.mem_filter.mpr
        refine ⟨?_,decide_eq_true (List.mem_map.mpr ⟨p,hh.1,hpu⟩)⟩
        have huse : p.1 ∈ useful := of_decide_eq_true hh.2
        exact hpu ▸ huse
      · intro hm
        have hh := List.mem_filter.mp hm
        obtain ⟨p,hp,hpu⟩ := List.mem_map.mp (of_decide_eq_true hh.2)
        apply List.mem_map.mpr
        exact ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true (by simpa only [hpu] using hh.1)⟩,hpu⟩)
  simpa only [List.length_map] using hperm.length_eq

theorem actual_weight_sum {n : Nat} (edge : Fin n → Fin n → Bool)
    (anchors origins useful : List (Fin n)) (D : Nat)
    (ha : anchors.Nodup) (ho : origins.Nodup) (hu : useful.Nodup) :
    Exec.sumOn anchors (usefulWeight (Capacity.greedy edge anchors D origins) useful) =
      (Exec.assignedUseful useful (Capacity.greedy edge anchors D origins)).length := by
  let ps := Capacity.greedy edge anchors D origins
  have hp : ∀ p ∈ usefulPairs ps useful, p.2 ∈ anchors := by
    intro p hpm
    exact (Capacity.greedy_incident edge anchors origins D p (List.mem_filter.mp hpm).1).1
  have hx := sumLoads_exact anchors (usefulPairs ps useful) ha hp
  change Exec.sumOn anchors (usefulWeight ps useful) = _
  exact hx.trans (usefulPairs_length ps useful (Capacity.greedy_nodup edge anchors origins D ho) hu)

theorem actual_mean {Ω : Type} {n : Nat} (outcomes : List Ω) (edge : Fin n → Fin n → Bool)
    (anchors origins useful : List (Fin n)) (D m : Nat) (selected : Ω → Fin n → Bool)
    (ha : anchors.Nodup) (ho : origins.Nodup) (hu : useful.Nodup)
    (hm : ∀ z ∈ anchors, outcomes.countP (fun ω => selected ω z) = m) :
    Exec.sumOn outcomes (covered anchors (usefulWeight (Capacity.greedy edge anchors D origins) useful) selected) =
      m*(Exec.assignedUseful useful (Capacity.greedy edge anchors D origins)).length := by
  rw [covered_mean_numerator outcomes anchors _ selected m hm,actual_weight_sum edge anchors origins useful D ha ho hu]

theorem right_mean_minimum (p measure W : Nat) (hmeasure : 0 < measure) (hW : measure ≤ 12*W) :
    a*D2.D measure*(p*p) ≤ 12*((rightCutoff p measure)*p*W) := by
  have hk : p*a*D2.D measure ≤ (rightCutoff p measure)*measure :=
    (ceilDiv_le_iff _ _ _ hmeasure).mp (Nat.le_refl _)
  have h1 := Nat.mul_le_mul_left p hk
  have h2 := Nat.mul_le_mul_left ((rightCutoff p measure)*p) hW
  have he : p*((rightCutoff p measure)*measure) = ((rightCutoff p measure)*p)*measure := by
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [he] at h1
  have hh := Nat.le_trans h1 h2
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

end Sampling
end SmallDiameterColoring

