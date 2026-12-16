import SmallDiameterColoring.C65Trimming17
import SmallDiameterColoring.C65RationalMoments17

namespace SmallDiameterColoring.D3C65
open scoped BigOperators

private theorem rational_sum_mono17 {Ω : Type} (xs : List Ω) (f g : Ω → ℚ)
    (h : ∀s∈xs,f s≤g s) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons s ss ih =>
    have hs := h s (by simp)
    have tail := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons,List.sum_cons]
    linarith

theorem trim_seed_from_moments17 {Ω V I : Type} [DecidableEq V] [DecidableEq I]
    (outcomes : List Ω) (hn : outcomes≠[]) (vertices : Finset V) (paths : Finset I)
    (weights : Ω → I → ℚ) (source target : I → V)
    (nonneg : ∀s∈outcomes,∀r∈paths,0≤weights s r)
    (ends : ∀r∈paths,source r∈vertices ∧ target r∈vertices)
    (D a b : ℚ) (hD : 0<D)
    (mass : (outcomes.length:ℚ)*a≤
      (outcomes.map (fun s => ∑r∈paths,weights s r)).sum)
    (energy : (outcomes.map (fun s => ∑u∈vertices,
      (endpointLoad17 paths (weights s) source target u)^2)).sum≤(outcomes.length:ℚ)*b) :
    ∃s,bestSeed17 outcomes (fun s => retainedMass17 vertices paths (weights s) source target D)=some s ∧
      s∈outcomes ∧ a-b/D≤retainedMass17 vertices paths (weights s) source target D := by
  apply bestSeed_average17 outcomes _ hn (a-b/D)
  let retained := fun s => retainedMass17 vertices paths (weights s) source target D
  let lost := fun s => lostMass17 paths (weights s) source target D
  have budget : D*(outcomes.map lost).sum≤(outcomes.length:ℚ)*b := by
    have h := rational_sum_mono17 outcomes
      (fun s => D*lost s)
      (fun s => ∑u∈vertices,(endpointLoad17 paths (weights s) source target u)^2)
      (fun s hs => trim_loss_square17 vertices paths (weights s) source target (nonneg s hs) ends D hD)
    rw [List.sum_map_mul_left] at h
    exact h.trans energy
  have identity : (outcomes.map retained).sum+(outcomes.map lost).sum=
      (outcomes.map (fun s => ∑r∈paths,weights s r)).sum := by
    rw [←List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    exact trim_mass_identity17 vertices paths (weights s) source target D
  have scaled := mul_le_mul_of_nonneg_left mass (le_of_lt hD)
  have algebra : D*((outcomes.length:ℚ)*(a-b/D))=
      D*(outcomes.length:ℚ)*a-(outcomes.length:ℚ)*b := by
    field_simp [ne_of_gt hD]
    ring
  apply (mul_le_mul_left hD).mp
  rw [algebra]
  dsimp [retained,lost] at *
  nlinarith

end SmallDiameterColoring.D3C65
