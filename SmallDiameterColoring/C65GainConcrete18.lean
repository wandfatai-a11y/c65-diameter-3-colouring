import SmallDiameterColoring.C65GainSample18
import SmallDiameterColoring.C65ForestCounting18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 Survival Persistence Sampling Parameters18
open SmallDiameterColoring.C65.Geometry17

def gainForest18 {n : Nat} (I : Instance n) : Option (List (PhaseTree18 n)) :=
  if large : largeCheck18 (mu (encodedState I))=true then
    let hp := lt_trans (quantitative18 _ large).positive (quantitative18 _ large).primeLower
    (chooseGoodSeed17 (shadowGraph I) (encodedState I) hp (cutoff18 (mu (encodedState I)))).map fun seed =>
      forest18 I
        (sample (encodedState I) _ hp (ternaryVertices (encodedState I)) seed (cutoff18 (mu (encodedState I))))
        (goodFamily17 (shadowGraph I) (encodedState I) hp (cutoff18 (mu (encodedState I))) seed
          (64*(mu (encodedState I):ℚ)*sampleRate18 (mu (encodedState I))))
  else none

theorem phase_root_measure18 {n : Nat} (I : Instance n) (seeds : List (Fin n))
    (paths : Finset (Route n)) (guess : Coloring n) :
    (ternarySet (phase18 I seeds paths guess).state).card≤(ternarySet I).card := by
  change (ternarySet (grow18 I paths _ (sampleChild I seeds guess)).state).card≤_
  rw [grow_state18]
  exact measure_mono18 I _ (fun u => ((close_spec _).2.2.1 u).trans (restrict_dom_subset I _ u))

theorem forest_certified18 {n : Nat} (I : Instance n) (seeds : List (Fin n))
    (paths : Finset (Route n)) (rho : ℚ) (q : Nat) (ready : Ready18 I seeds paths rho q) :
    ∀t∈forest18 I seeds paths,
      (∃guess∈colorings seeds,Certified18 I seeds guess paths q t) ∧
      (ternarySet t.state).card≤(ternarySet I).card := by
  intro t ht
  obtain ⟨guess,hg,eq⟩ := List.mem_map.mp ht
  subst t
  exact ⟨⟨guess,hg,phase_certified18 I seeds paths rho q ready guess⟩,phase_root_measure18 I seeds paths guess⟩

theorem gain_phase_concrete18 {n : Nat} (I : Instance n) (closed : Closed I)
    (hr : rejected I=false) (hd : DiameterAtMostThree (strongShadow I))
    (large : largeCheck18 (mu (encodedState I))=true)
    (quiet : WeakQuiet18 (shadowGraph I) (encodedState I)) :
    ∃seeds paths trees,
      seeds.length≤cutoff18 (mu (encodedState I)) ∧
      Ready18 I seeds paths (sampleRate18 (mu (encodedState I))) (q18 (mu (encodedState I))) ∧
      gainForest18 I=some trees ∧ trees=forest18 I seeds paths ∧ trees.length=3^seeds.length ∧
      (∀f,Models I f ↔ ∃t∈trees,∃J∈t.exits,Models J f) ∧
      (∀t∈trees,∀J∈t.exits,Closed J ∧ rejected J=false ∧
        (∀u,J.dom u⊆I.dom u) ∧ J.forbidden=I.forbidden ∧ (ternarySet I).card<8192*lost18 I J) := by
  obtain ⟨seed,chosen,member,size,ready⟩ := gain_sample_ready18 I closed hr hd large quiet
  let hp := lt_trans (quantitative18 _ large).positive (quantitative18 _ large).primeLower
  let seeds := sample (encodedState I) _ hp (ternaryVertices (encodedState I)) seed (cutoff18 (mu (encodedState I)))
  let paths := goodFamily17 (shadowGraph I) (encodedState I) hp (cutoff18 (mu (encodedState I))) seed
    (64*(mu (encodedState I):ℚ)*sampleRate18 (mu (encodedState I)))
  let trees := forest18 I seeds paths
  have ready' : Ready18 I seeds paths (sampleRate18 (mu (encodedState I))) (q18 (mu (encodedState I))) := ready
  refine ⟨seeds,paths,trees,size,ready',?_,rfl,forest_length18 I seeds paths,
    forest_coverage18 I seeds paths _ _ ready',?_⟩
  · rw [gainForest18,dif_pos large]
    dsimp only
    rw [chosen]
    rfl
  · intro t ht J hj
    obtain ⟨⟨guess,hg,cert⟩,bound⟩ := forest_certified18 I seeds paths _ _ ready' t ht
    obtain ⟨inv,accepted,progress⟩ := cert.exit_spec J hj
    exact ⟨inv.2.2,accepted,fun u => (inv.1 u).trans (restrict_dom_subset I _ u),inv.2.1,progress⟩

def forestVisits18 {n : Nat} (trees : List (PhaseTree18 n)) : Nat :=
  (trees.map (fun t => t.addresses.length)).sum

theorem forestVisits_encode18 {n : Nat} (trees : List (PhaseTree18 n)) :
    Controller18.forestVisits18 (trees.map encodeTree18)=forestVisits18 trees := by
  simp only [Controller18.forestVisits18,forestVisits18,List.map_map,Function.comp_def,encodeTree_addresses18]

theorem gain_forest_subexponential18 {n : Nat} (I : Instance n)
    (seeds : List (Fin n)) (paths : Finset (Route n))
    (ready : Ready18 I seeds paths (sampleRate18 (mu (encodedState I))) (q18 (mu (encodedState I))))
    (small : 4*seeds.length≤q18 (mu (encodedState I))) :
    (forestVisits18 (forest18 I seeds paths):ℝ)≤
      (2:ℝ)^(Analysis18.phaseExponent18*Analysis.psi (mu (encodedState I))) := by
  let trees := forest18 I seeds paths
  have cert : ∀t∈trees.map encodeTree18,
      Controller18.ProgressTree18 (q18 (mu (encodedState I))) t ∧ Controller18.RejectLeaves18 t ∧
        mu t.state≤mu (encodedState I) := by
    intro t ht
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp ht
    subst t
    obtain ⟨⟨guess,hg,checked⟩,bound⟩ := forest_certified18 I seeds paths _ _ ready u hu
    exact ⟨checked.encoded_progress,checked.encoded_rejectLeaves,
      by simpa only [encodeTree_state18,encodedState_measure] using bound⟩
  have bound := Controller18.forest_sample_subexponential18 (trees.map encodeTree18)
    (mu (encodedState I)) seeds.length ready.measure_pos small
    (by simp only [List.length_map,trees,forest_length18]; exact le_refl _) cert
  simpa only [forestVisits_encode18] using bound

theorem gain_macro_concrete_subexponential18 {n : Nat} (I : Instance n) (closed : Closed I)
    (hr : rejected I=false) (hd : DiameterAtMostThree (strongShadow I))
    (large : largeCheck18 (mu (encodedState I))=true)
    (quiet : WeakQuiet18 (shadowGraph I) (encodedState I)) :
    ∃trees,gainForest18 I=some trees ∧
      (∀f,Models I f ↔ ∃t∈trees,∃J∈t.exits,Models J f) ∧
      (∀t∈trees,∀J∈t.exits,Closed J ∧ rejected J=false ∧
        (∀u,J.dom u⊆I.dom u) ∧ J.forbidden=I.forbidden ∧ (ternarySet I).card<8192*lost18 I J) ∧
      (forestVisits18 trees:ℝ)≤
        (2:ℝ)^(Analysis18.phaseExponent18*Analysis.psi (mu (encodedState I))) := by
  obtain ⟨seeds,paths,trees,size,ready,computed,eq,shape,cover,exits⟩ :=
    gain_phase_concrete18 I closed hr hd large quiet
  have small := (Nat.mul_le_mul_left 4 size).trans (quantitative18 _ large).cutoffSmall
  have count := gain_forest_subexponential18 I seeds paths ready small
  rw [←eq] at count
  exact ⟨trees,computed,cover,exits,count⟩

end SmallDiameterColoring.D3C65.Gain.Phase18
