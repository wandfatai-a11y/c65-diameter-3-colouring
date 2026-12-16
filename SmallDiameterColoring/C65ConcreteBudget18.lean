import SmallDiameterColoring.C65OrdinaryPhase18
import SmallDiameterColoring.C65ControllerCounting18
import SmallDiameterColoring.C65ForestCounting18

namespace SmallDiameterColoring.D3C65.Controller18
open Exec D3 Sampling Survival Parameters18 Analysis18
open SmallDiameterColoring.C65.Geometry17
noncomputable section

def forestExits18 {n : Nat} (trees : List (PhaseTree18 n)) : List (State n) :=
  trees.flatMap PhaseTree18.exits

def exitMass18 {n : Nat} (A : ℝ) (trees : List (PhaseTree18 n)) : ℝ :=
  ((forestExits18 trees).map fun s => Analysis.weight A (mu s)).sum

theorem forest_exit_visits18 {n : Nat} (trees : List (PhaseTree18 n)) :
    (forestExits18 trees).length≤forestVisits18 trees := by
  induction trees with
  | nil => simp [forestExits18,forestVisits18]
  | cons t ts ih =>
    have bound := tree_exit_count18 t
    have exactCount := tree_all_nodes18 t
    simp only [forestExits18,List.flatMap_cons,List.length_append,forestVisits18,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem phase_exit_fraction18 {n : Nat} (initial s : State n)
    (restrict : Restricts (sem s) (sem initial))
    (progress : mu initial<8192*lost18 initial s) :
    (mu s:ℝ)≤(1-(1:ℝ)/8192)*mu initial := by
  have lost := lost_ternary_count initial s restrict
  change lost18 initial s+mu s=mu initial at lost
  have natPaid : 8192*mu s≤8191*mu initial := by omega
  have realPaid : (8192:ℝ)*mu s≤8191*(mu initial:ℝ) := by exact_mod_cast natPaid
  linarith

theorem exit_mass_bound18 {n : Nat} (trees : List (PhaseTree18 n)) (m : Nat) (A : ℝ)
    (ha : 0≤A)
    (bounds : ∀s∈forestExits18 trees,(mu s:ℝ)≤(1-(1:ℝ)/8192)*m) :
    exitMass18 A trees≤(forestVisits18 trees:ℝ)*Analysis.weight A ((1-(1:ℝ)/8192)*m) := by
  have point : ∀s∈forestExits18 trees,Analysis.weight A (mu s)≤
      Analysis.weight A ((1-(1:ℝ)/8192)*m) := by
    intro s hs
    unfold Analysis.weight
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    exact mul_le_mul_of_nonneg_left (Analysis.psi_mono (Nat.cast_nonneg _) (bounds s hs)) ha
  have summed := List.sum_le_sum (l:=forestExits18 trees) point
  have constant : ((forestExits18 trees).map fun _ => Analysis.weight A ((1-(1:ℝ)/8192)*m)).sum=
      ((forestExits18 trees).length:ℝ)*Analysis.weight A ((1-(1:ℝ)/8192)*m) := by
    induction forestExits18 trees with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]; ring
  rw [constant] at summed
  have card : ((forestExits18 trees).length:ℝ)≤(forestVisits18 trees:ℝ) := by exact_mod_cast forest_exit_visits18 trees
  exact summed.trans (mul_le_mul_of_nonneg_right card (Analysis.weight_pos A _).le)

theorem ordinary_macro_budget18 {n : Nat} (G : EGraph n) (initial : State n)
    (hs : Saturated G initial) (hr : reject initial=false)
    (hd : DiameterAtMostThree (simpleOf G)) (large : largeCheck18 (mu initial)=true)
    (quiet : quietCheck18 G initial=true) :
    ∃trees, ordinaryForest18 G initial=some trees ∧
      (forestVisits18 trees:ℝ)≤(2:ℝ)^(phaseExponent18*Analysis.psi (mu initial)) ∧
      exitMass18 globalExponent18 trees≤Analysis.weight globalExponent18 (mu initial) ∧
      (∀f,Valid G.graph (sem initial) f ↔ ∃s∈forestExits18 trees,Valid G.graph (sem s) f) ∧
      (∀s∈forestExits18 trees,mu s<mu initial) := by
  obtain ⟨seeds,paths,trees,size,ready,chosen,treeEq,length,coverage,exitSpec⟩ :=
    ordinary_phase_concrete18 G initial hs hr hd large quiet
  have quant := quantitative18 (mu initial) large
  have cert : ∀t∈trees,ProgressTree18 (q18 (mu initial)) t ∧ RejectLeaves18 t ∧ mu t.state≤mu initial := by
    intro t ht
    rw [treeEq] at ht
    obtain ⟨⟨guess,hg,proof⟩,measure⟩ := forest_certified18 G initial seeds paths _ _ ready t ht
    exact ⟨proof.progress_tree,proof.reject_leaves,measure⟩
  have guesses : trees.length≤3^(cutoff18 (mu initial)) := by
    rw [length]
    exact Nat.pow_le_pow_right (by decide) size
  have count := forest_sample_count18 trees (mu initial) (q18 (mu initial)) (cutoff18 (mu initial))
    ready.progress_pos guesses cert
  have countReal : (forestVisits18 trees:ℝ)≤(traceEnvelope18 (mu initial) (q18 (mu initial)) (cutoff18 (mu initial)):ℝ) := by exact_mod_cast count
  have countBound := countReal.trans (trace_envelope_subexponential18 quant.positive quant.cutoffSmall)
  have shrink : ∀s∈forestExits18 trees,(mu s:ℝ)≤(1-(1:ℝ)/8192)*mu initial := by
    intro s hmem
    obtain ⟨t,ht,hst⟩ := List.mem_flatMap.mp hmem
    obtain ⟨sat,nonempty,restriction,progress⟩ := exitSpec t ht s hst
    exact phase_exit_fraction18 initial s restriction progress
  have mass := (exit_mass_bound18 trees (mu initial) globalExponent18
    (by norm_num [globalExponent18]) shrink).trans
      ((mul_le_mul_of_nonneg_right countReal (Analysis.weight_pos globalExponent18 _).le).trans
        (macro_envelope_conservation18 quant.positive quant.cutoffSmall))
  refine ⟨trees,chosen,countBound,mass,?_,?_⟩
  · intro f
    constructor
    · intro valid
      obtain ⟨t,ht,s,hst,hvalid⟩ := (coverage f).mp valid
      exact ⟨s,List.mem_flatMap.mpr ⟨t,ht,hst⟩,hvalid⟩
    · rintro ⟨s,hs,hvalid⟩
      obtain ⟨t,ht,hst⟩ := List.mem_flatMap.mp hs
      exact (coverage f).mpr ⟨t,ht,s,hst,hvalid⟩
  · intro s hmem
    obtain ⟨t,ht,hst⟩ := List.mem_flatMap.mp hmem
    obtain ⟨sat,nonempty,restriction,progress⟩ := exitSpec t ht s hst
    have lost := lost_ternary_count initial s restriction
    change lost18 initial s+mu s=mu initial at lost
    omega

end
end SmallDiameterColoring.D3C65.Controller18
