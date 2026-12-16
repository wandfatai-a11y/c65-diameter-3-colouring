import SmallDiameterColoring.C65Weighted17
import Mathlib.Data.List.MinMax

namespace SmallDiameterColoring.D3C65

open scoped BigOperators

section Trimming
variable {V I : Type} [DecidableEq V] [DecidableEq I]

def endpointLoad17 (paths : Finset I) (weight : I → ℚ) (source target : I → V) (u : V) : ℚ :=
  ∑ r∈paths, if source r=u ∨ target r=u then weight r else 0

def retainedMass17 (vertices : Finset V) (paths : Finset I) (weight : I → ℚ)
    (source target : I → V) (D : ℚ) : ℚ :=
  ∑ r∈paths, if endpointLoad17 paths weight source target (source r)≤D ∧
    endpointLoad17 paths weight source target (target r)≤D then weight r else 0

def lostMass17 (paths : Finset I) (weight : I → ℚ) (source target : I → V) (D : ℚ) : ℚ :=
  ∑ r∈paths, if D<endpointLoad17 paths weight source target (source r) ∨
    D<endpointLoad17 paths weight source target (target r) then weight r else 0

def removedMass17 (paths : Finset I) (weight : I → ℚ) (source target : I → V)
    (bad : Finset V) : ℚ :=
  ∑r∈paths,if source r∈bad ∨ target r∈bad then weight r else 0

def retainedPaths17 (paths : Finset I) (weight : I → ℚ) (source target : I → V)
    (D : ℚ) : Finset I :=
  paths.filter (fun r => endpointLoad17 paths weight source target (source r)≤D ∧
    endpointLoad17 paths weight source target (target r)≤D)

theorem trim_endpoint_cap17 (paths : Finset I) (weight : I → ℚ)
    (source target : I → V) (hweight : ∀r∈paths,0≤weight r) (D : ℚ) (hD : 0≤D) (u : V) :
    endpointLoad17 (retainedPaths17 paths weight source target D) weight source target u≤D := by
  by_cases small : endpointLoad17 paths weight source target u≤D
  · apply le_trans ?_ small
    unfold endpointLoad17
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ paths)
    intro r hr hn
    split_ifs <;> (first | exact hweight r hr | exact le_rfl)
  · have zero : endpointLoad17 (retainedPaths17 paths weight source target D) weight source target u=0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have good := (Finset.mem_filter.mp hr).2
      split_ifs with incident
      · rcases incident with hs|ht
        · have b := good.1; rw [hs] at b; exact False.elim (small b)
        · have b := good.2; rw [ht] at b; exact False.elim (small b)
      · rfl
    rw [zero]
    exact hD

theorem removed_mass_le_endpoint_sum17 (paths : Finset I) (weight : I → ℚ)
    (source target : I → V) (bad : Finset V) (hweight : ∀r∈paths,0≤weight r) :
    removedMass17 paths weight source target bad≤
      ∑u∈bad,endpointLoad17 paths weight source target u := by
  have point : ∀r∈paths,(if source r∈bad ∨ target r∈bad then weight r else 0)≤
      ∑u∈bad,if source r=u ∨ target r=u then weight r else 0 := by
    intro r hr
    have hn : ∀u∈bad,0≤(if source r=u ∨ target r=u then weight r else 0) := by
      intro u hu; split_ifs <;> (first | exact hweight r hr | exact le_rfl)
    split_ifs with h
    · rcases h with hs|ht
      · have b := Finset.single_le_sum hn hs
        simpa only [eq_self,true_or,ite_true] using b
      · have b := Finset.single_le_sum hn ht
        simpa only [eq_self,or_true,ite_true] using b
    · exact Finset.sum_nonneg hn
  have total := Finset.sum_le_sum point
  unfold removedMass17
  apply total.trans_eq
  rw [Finset.sum_comm]
  rfl

theorem removed_mass_budget17 (paths : Finset I) (weight : I → ℚ)
    (source target : I → V) (bad : Finset V) (hweight : ∀r∈paths,0≤weight r)
    (D0 : ℚ) (cap : ∀u∈bad,endpointLoad17 paths weight source target u≤D0) :
    removedMass17 paths weight source target bad≤(bad.card:ℚ)*D0 := by
  apply (removed_mass_le_endpoint_sum17 paths weight source target bad hweight).trans
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum cap

theorem trim_mass_identity17 (vertices : Finset V) (paths : Finset I) (weight : I → ℚ)
    (source target : I → V) (D : ℚ) :
    retainedMass17 vertices paths weight source target D+lostMass17 paths weight source target D=
      ∑r∈paths,weight r := by
  unfold retainedMass17 lostMass17
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hs : endpointLoad17 paths weight source target (source r)≤D <;>
    by_cases ht : endpointLoad17 paths weight source target (target r)≤D <;>
    simp_all

theorem endpointLoad_nonneg17 (paths : Finset I) (weight : I → ℚ) (source target : I → V)
    (hweight : ∀r∈paths,0≤weight r) (u : V) :
    0≤endpointLoad17 paths weight source target u := by
  apply Finset.sum_nonneg
  intro r hr
  split_ifs <;> (first | exact hweight r hr | exact le_rfl)

theorem trim_loss_charge17 (vertices : Finset V) (paths : Finset I) (weight : I → ℚ)
    (source target : I → V) (hweight : ∀r∈paths,0≤weight r)
    (ends : ∀r∈paths, source r∈vertices ∧ target r∈vertices) (D : ℚ) :
    lostMass17 paths weight source target D≤
      ∑u∈vertices, if D<endpointLoad17 paths weight source target u then
        endpointLoad17 paths weight source target u else 0 := by
  have point : ∀ r∈paths,
      (if D<endpointLoad17 paths weight source target (source r) ∨
          D<endpointLoad17 paths weight source target (target r) then weight r else 0)≤
      ∑u∈vertices, if D<endpointLoad17 paths weight source target u then
        (if source r=u ∨ target r=u then weight r else 0) else 0 := by
    intro r hr
    have nonneg : ∀u∈vertices,0≤(if D<endpointLoad17 paths weight source target u then
        (if source r=u ∨ target r=u then weight r else 0) else 0) := by
      intro u hu; split_ifs <;> (first | exact hweight r hr | exact le_rfl)
    split_ifs with bad
    · rcases bad with hs|ht
      · have b := Finset.single_le_sum nonneg (ends r hr).1
        simpa only [hs,ite_true,true_or,eq_self] using b
      · have b := Finset.single_le_sum nonneg (ends r hr).2
        simpa only [ht,ite_true,or_true,eq_self] using b
    · exact Finset.sum_nonneg nonneg
  have summed := Finset.sum_le_sum point
  unfold lostMass17 at *
  apply summed.trans_eq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases bad : D<endpointLoad17 paths weight source target u
  · simp only [bad,ite_true]
    rfl
  · simp only [bad,ite_false,Finset.sum_const_zero]

theorem overloaded_square_charge17 (vertices : Finset V) (load : V → ℚ) (D : ℚ)
    (hD : 0≤D) (hn : ∀u∈vertices,0≤load u) :
    D*(∑u∈vertices,if D<load u then load u else 0)≤∑u∈vertices,(load u)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  by_cases h : D<load u
  · simp only [h,ite_true]
    nlinarith [hn u hu]
  · simp only [h,ite_false,mul_zero]
    exact sq_nonneg _

theorem trim_loss_square17 (vertices : Finset V) (paths : Finset I) (weight : I → ℚ)
    (source target : I → V) (hweight : ∀r∈paths,0≤weight r)
    (ends : ∀r∈paths,source r∈vertices ∧ target r∈vertices) (D : ℚ) (hD : 0<D) :
    D*lostMass17 paths weight source target D≤
      ∑u∈vertices,(endpointLoad17 paths weight source target u)^2 := by
  exact (mul_le_mul_of_nonneg_left (trim_loss_charge17 vertices paths weight source target hweight ends D)
    (le_of_lt hD)).trans (overloaded_square_charge17 vertices _ D (le_of_lt hD)
      (fun u _ => endpointLoad_nonneg17 paths weight source target hweight u))

end Trimming

def bestSeed17 {Ω : Type} (outcomes : List Ω) (score : Ω → ℚ) : Option Ω :=
  outcomes.argmax score

theorem bestSeed_spec17 {Ω : Type} (outcomes : List Ω) (score : Ω → ℚ)
    (hn : outcomes≠[]) : ∃s, bestSeed17 outcomes score=some s ∧ s∈outcomes ∧
      ∀t∈outcomes,score t≤score s := by
  have someSeed : bestSeed17 outcomes score≠none := by
    intro hnone
    apply hn
    exact (List.argmax_eq_none (f:=score) (l:=outcomes)).mp hnone
  cases h : bestSeed17 outcomes score with
  | none => exact False.elim (someSeed h)
  | some s =>
    have hm : s∈outcomes.argmax score := by
      change s∈bestSeed17 outcomes score
      rw [h]
      simp
    exact ⟨s,rfl,List.argmax_mem hm,fun t ht => List.le_of_mem_argmax ht hm⟩

theorem bestSeed_average17 {Ω : Type} (outcomes : List Ω) (score : Ω → ℚ)
    (hn : outcomes≠[]) (a : ℚ)
    (mean : (outcomes.length:ℚ)*a≤(outcomes.map score).sum) :
    ∃s,bestSeed17 outcomes score=some s ∧ s∈outcomes ∧ a≤score s := by
  obtain ⟨s,hs,hmem,hmax⟩ := bestSeed_spec17 outcomes score hn
  have aux : ∀xs : List Ω,(∀t∈xs,score t≤score s) →
      (xs.map score).sum≤(xs.length:ℚ)*score s := by
    intro xs
    induction xs with
    | nil => simp
    | cons t ts ih =>
      intro hx
      have ht := hx t (by simp)
      have tail := ih (by intro u hu; exact hx u (by simp [hu]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith
  have bound := aux outcomes hmax
  have positive : (0:ℚ)<outcomes.length := by exact_mod_cast List.length_pos_iff.mpr hn
  exact ⟨s,hs,hmem,(mul_le_mul_left positive).mp (mean.trans bound)⟩

end SmallDiameterColoring.D3C65
