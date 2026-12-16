import SmallDiameterColoring.C65Trimming17
import SmallDiameterColoring.D3Orientation12

namespace SmallDiameterColoring.D3C65.Survival
open Exec D3
open scoped BigOperators

def activeSet {n : Nat} (s : State n) : Finset (Fin n) := (activeVertices s).toFinset

theorem activeSet_card {n : Nat} (s : State n) : (activeSet s).card=mu s := by
  exact (List.toFinset_card_of_nodup ((finRange_nodup n).filter _)).trans (activeVertices_length s)

theorem activeSet_monotone {n : Nat} (initial current : State n)
    (restrict : Restricts (sem current) (sem initial)) : activeSet current⊆activeSet initial := by
  intro v hv
  have ht := (mem_activeVertices current v).mp (List.mem_toFinset.mp hv)
  exact List.mem_toFinset.mpr ((mem_activeVertices initial v).mpr (fun c => restrict v c (ht c)))

theorem lost_ternary_count {n : Nat} (initial current : State n)
    (restrict : Restricts (sem current) (sem initial)) :
    (activeSet initial\activeSet current).card+mu current=mu initial := by
  simpa only [activeSet_card] using Finset.card_sdiff_add_card_eq_card (activeSet_monotone initial current restrict)

section FiniteMass
variable {I V : Type} [DecidableEq I] [DecidableEq V]

def liveFamily (paths : Finset I) (source target : I → V) (current : Finset V) : Finset I :=
  paths.filter fun r => source r∈current ∧ target r∈current

theorem live_removed_identity (paths : Finset I) (weight : I → ℚ) (source target : I → V)
    (initial current : Finset V) (ends : ∀r∈paths,source r∈initial ∧ target r∈initial) :
    (∑r∈liveFamily paths source target current,weight r)+
      removedMass17 paths weight source target (initial\current)=∑r∈paths,weight r := by
  unfold liveFamily removedMass17
  rw [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have initialSource := (ends r hr).1
  have initialTarget := (ends r hr).2
  by_cases hs : source r∈current <;> by_cases ht : target r∈current <;>
    simp [Finset.mem_sdiff,initialSource,initialTarget,hs,ht]

theorem surviving_mass (paths : Finset I) (weight : I → ℚ) (source target : I → V)
    (initial current : Finset V) (ends : ∀r∈paths,source r∈initial ∧ target r∈initial)
    (nonnegative : ∀r∈paths,0≤weight r) (D0 : ℚ)
    (cap : ∀u∈initial\current,endpointLoad17 paths weight source target u≤D0) :
    (∑r∈paths,weight r)-((initial\current).card:ℚ)*D0≤
      ∑r∈liveFamily paths source target current,weight r := by
  have identity := live_removed_identity paths weight source target initial current ends
  have loss := removed_mass_budget17 paths weight source target (initial\current) nonnegative D0 cap
  linarith

def sourceScore (paths : Finset I) (weight : I → ℚ) (source : I → V) (v : V) : ℚ :=
  ∑r∈paths,if source r=v then weight r else 0

theorem source_scores_total (vertices : List V) (nodup : vertices.Nodup)
    (paths : Finset I) (weight : I → ℚ) (source : I → V)
    (covered : ∀r∈paths,source r∈vertices) :
    (vertices.map (sourceScore paths weight source)).sum=∑r∈paths,weight r := by
  rw [←List.sum_toFinset _ nodup]
  unfold sourceScore
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  have member := List.mem_toFinset.mpr (covered r hr)
  simp [member]

-- A deterministic rational argmax, not a source selected from an unknown colouring.
theorem best_source_mass (vertices : List V) (nodup : vertices.Nodup) (nonempty : vertices≠[])
    (paths : Finset I) (weight : I → ℚ) (source : I → V)
    (covered : ∀r∈paths,source r∈vertices) :
    ∃v,bestSeed17 vertices (sourceScore paths weight source)=some v ∧ v∈vertices ∧
      (∑r∈paths,weight r)≤(vertices.length:ℚ)*sourceScore paths weight source v := by
  have total := source_scores_total vertices nodup paths weight source covered
  have positive : (0:ℚ)<vertices.length := by exact_mod_cast List.length_pos_iff.mpr nonempty
  let average := (∑r∈paths,weight r)/(vertices.length:ℚ)
  have mean : (vertices.length:ℚ)*average≤(vertices.map (sourceScore paths weight source)).sum := by
    rw [total]
    dsimp [average]
    exact (mul_div_cancel₀ _ (ne_of_gt positive)).le
  obtain ⟨v,choice,member,bound⟩ := bestSeed_average17 vertices _ nonempty average mean
  refine ⟨v,choice,member,?_⟩
  have paid := mul_le_mul_of_nonneg_left bound positive.le
  dsimp [average] at paid
  simpa only [mul_div_cancel₀ _ (ne_of_gt positive)] using paid

end FiniteMass
end SmallDiameterColoring.D3C65.Survival
