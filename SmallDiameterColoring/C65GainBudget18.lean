import SmallDiameterColoring.C65GainConcrete18
import SmallDiameterColoring.C65ConcreteBudget18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 Survival Persistence Sampling Parameters18 Analysis18
open SmallDiameterColoring.C65.Geometry17

def forestExits18 {n : Nat} (trees : List (PhaseTree18 n)) : List (Instance n) :=
  trees.flatMap PhaseTree18.exits

noncomputable def exitMass18 {n : Nat} (A : ℝ) (trees : List (PhaseTree18 n)) : ℝ :=
  ((forestExits18 trees).map (fun I => Analysis.weight A (ternarySet I).card)).sum

theorem encodeTree_exits18 {n : Nat} (t : PhaseTree18 n) :
    (encodeTree18 t).exits=t.exits.map encodedState := by
  induction t with
  | rejected I => rfl
  | exit I => rfl
  | step I v c l r ihl ihr =>
    simp only [encodeTree18,Controller18.PhaseTree18.exits,PhaseTree18.exits,List.map_append,ihl,ihr]

theorem forestExits_encode18 {n : Nat} (trees : List (PhaseTree18 n)) :
    Controller18.forestExits18 (trees.map encodeTree18)=(forestExits18 trees).map encodedState := by
  induction trees with
  | nil => rfl
  | cons t ts ih =>
    simpa only [List.map_cons,Controller18.forestExits18,List.flatMap_cons,
      forestExits18,List.map_append,encodeTree_exits18] using congrArg ((t.exits.map encodedState) ++ ·) ih

theorem exitMass_encode18 {n : Nat} (trees : List (PhaseTree18 n)) (A : ℝ) :
    Controller18.exitMass18 A (trees.map encodeTree18)=exitMass18 A trees := by
  simp only [Controller18.exitMass18,exitMass18,forestExits_encode18,List.map_map,
    Function.comp_def,encodedState_measure]

theorem phase_exit_fraction18 {n : Nat} (I J : Instance n)
    (shrinks : ∀u,J.dom u⊆I.dom u) (progress : (ternarySet I).card<8192*lost18 I J) :
    ((ternarySet J).card:ℝ)≤(1-(1:ℝ)/8192)*(ternarySet I).card := by
  have restricts : Restricts (sem (encodedState J)) (sem (encodedState I)) := by
    intro u c hc
    exact (encodedState_sem I u c).mpr (shrinks u ((encodedState_sem J u c).mp hc))
  have paid : mu (encodedState I)<8192*Controller18.lost18 (encodedState I) (encodedState J) := by
    simpa only [encodedState_measure,Controller18.lost18,encoded_active,lost18] using progress
  simpa only [encodedState_measure] using Controller18.phase_exit_fraction18 _ _ restricts paid

theorem gain_macro_budget18 {n : Nat} (I : Instance n) (closed : Closed I)
    (hr : rejected I=false) (hd : DiameterAtMostThree (strongShadow I))
    (large : largeCheck18 (mu (encodedState I))=true)
    (quiet : WeakQuiet18 (shadowGraph I) (encodedState I)) :
    ∃trees,gainForest18 I=some trees ∧
      (forestVisits18 trees:ℝ)≤(2:ℝ)^(phaseExponent18*Analysis.psi (mu (encodedState I))) ∧
      exitMass18 globalExponent18 trees≤Analysis.weight globalExponent18 (mu (encodedState I)) ∧
      (∀f,Models I f ↔ ∃J∈forestExits18 trees,Models J f) ∧
      (∀J∈forestExits18 trees,(ternarySet J).card<(ternarySet I).card) := by
  obtain ⟨seeds,paths,trees,size,ready,chosen,eq,length,cover,exits⟩ :=
    gain_phase_concrete18 I closed hr hd large quiet
  have quant := quantitative18 _ large
  have cert : ∀t∈trees.map encodeTree18,
      Controller18.ProgressTree18 (q18 (mu (encodedState I))) t ∧ Controller18.RejectLeaves18 t ∧ mu t.state≤mu (encodedState I) := by
    intro t ht
    obtain ⟨u,hu,he⟩ := List.mem_map.mp ht
    subst t
    rw [eq] at hu
    obtain ⟨⟨guess,hg,checked⟩,bound⟩ := forest_certified18 I seeds paths _ _ ready u hu
    exact ⟨checked.encoded_progress,checked.encoded_rejectLeaves,
      by simpa only [encodeTree_state18,encodedState_measure] using bound⟩
  have guesses : (trees.map encodeTree18).length≤3^cutoff18 (mu (encodedState I)) := by
    rw [List.length_map,length]
    exact Nat.pow_le_pow_right (by decide) size
  have count := Controller18.forest_sample_count18 (trees.map encodeTree18) _ _ _ ready.progress_pos guesses cert
  have countReal : (Controller18.forestVisits18 (trees.map encodeTree18):ℝ)≤
      (traceEnvelope18 (mu (encodedState I)) (q18 (mu (encodedState I))) (cutoff18 (mu (encodedState I))):ℝ) := by exact_mod_cast count
  have countBound := countReal.trans (trace_envelope_subexponential18 quant.positive quant.cutoffSmall)
  have shrink : ∀s∈Controller18.forestExits18 (trees.map encodeTree18),
      (mu s:ℝ)≤(1-(1:ℝ)/8192)*mu (encodedState I) := by
    intro s hs
    rw [forestExits_encode18] at hs
    obtain ⟨J,hj,he⟩ := List.mem_map.mp hs
    subst s
    obtain ⟨t,ht,hjt⟩ := List.mem_flatMap.mp hj
    obtain ⟨_,_,restriction,_,progress⟩ := exits t ht J hjt
    simpa only [encodedState_measure] using phase_exit_fraction18 I J restriction progress
  have mass := (Controller18.exit_mass_bound18 _ _ globalExponent18
    (by norm_num [globalExponent18]) shrink).trans
      ((mul_le_mul_of_nonneg_right countReal (Analysis.weight_pos globalExponent18 _).le).trans
        (macro_envelope_conservation18 quant.positive quant.cutoffSmall))
  refine ⟨trees,chosen,by simpa only [forestVisits_encode18] using countBound,
    by simpa only [exitMass_encode18] using mass,?_,?_⟩
  · intro f
    constructor
    · intro hf
      obtain ⟨t,ht,J,hj,valid⟩ := (cover f).mp hf
      exact ⟨J,List.mem_flatMap.mpr ⟨t,ht,hj⟩,valid⟩
    · rintro ⟨J,hj,valid⟩
      obtain ⟨t,ht,hjt⟩ := List.mem_flatMap.mp hj
      exact (cover f).mpr ⟨t,ht,J,hjt,valid⟩
  · intro J hj
    obtain ⟨t,ht,hjt⟩ := List.mem_flatMap.mp hj
    obtain ⟨_,_,restriction,_,progress⟩ := exits t ht J hjt
    have subset : ternarySet J⊆ternarySet I := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      apply Finset.Subset.antisymm (Finset.subset_univ _)
      rw [←(Finset.mem_filter.mp hu).2]
      exact restriction u
    have lost := Finset.card_sdiff_add_card_eq_card subset
    change lost18 I J+(ternarySet J).card=(ternarySet I).card at lost
    omega

end SmallDiameterColoring.D3C65.Gain.Phase18
