import SmallDiameterColoring.C65GainCounting18
import SmallDiameterColoring.C65Quiet18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 Survival Persistence Sampling Parameters18
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 1600000

theorem class_quiet_weak18 {n : Nat} (I : Instance n)
    (g : Fin n → Fin n → Palette)
    (h1 : NoB1 (shadowGraph I) (encodedState I) (delta18 (mu (encodedState I))))
    (h2 : NoB2 (shadowGraph I) (encodedState I) (longThreshold18 (mu (encodedState I))))
    (h3 : ∀v,Ternary (encodedState I) v → dest3Count (shadowGraph I) (encodedState I) v<longThreshold18 (mu (encodedState I)))
    (h4 : ∀v z,Ternary (encodedState I) v → Ternary (encodedState I) z → v≠z →
      ∀h,(classTargets I g v z h).card<longThreshold18 (mu (encodedState I))) :
    WeakQuiet18 (shadowGraph I) (encodedState I) := by
  exact ⟨h1,h2,h3,fun v z hv hz ne => gain_quiet_b4_count I g v z _ (h4 v z hv hz ne)⟩

-- No ordinary saturation and no assumed supply of primes or parameter inequalities.
theorem gain_sample_ready18 {n : Nat} (I : Instance n) (closed : Closed I)
    (hr : rejected I=false) (hd : DiameterAtMostThree (strongShadow I))
    (large : largeCheck18 (mu (encodedState I))=true)
    (quiet : WeakQuiet18 (shadowGraph I) (encodedState I)) :
    let m := mu (encodedState I)
    let p := primeValue18 m
    let hp : 0<p := by
      have q := quantitative18 m large
      exact lt_trans q.positive q.primeLower
    ∃seed,chooseGoodSeed17 (shadowGraph I) (encodedState I) hp (cutoff18 m)=some seed ∧
      seed∈bijectiveSeeds p ∧
      (sample (encodedState I) p hp (ternaryVertices (encodedState I)) seed (cutoff18 m)).length≤cutoff18 m ∧
      Ready18 I
        (sample (encodedState I) p hp (ternaryVertices (encodedState I)) seed (cutoff18 m))
        (goodFamily17 (shadowGraph I) (encodedState I) hp (cutoff18 m) seed
          (64*(m:ℚ)*sampleRate18 m)) (sampleRate18 m) (q18 m) := by
  dsimp only
  let m := mu (encodedState I)
  have q := quantitative18 m large
  have localReady := local_ready18 (shadowGraph I) (encodedState I)
    (gain_closed_endpoint_lists I closed (not_rejected_nonempty I hr)) quiet
    (by simpa only [shadowGraph_simple] using hd) large
  let p := primeValue18 m
  have hp : 0<p := lt_trans q.positive q.primeLower
  obtain ⟨seed,chosen,member,mass,cap,size⟩ := concrete_good_sample17
    (shadowGraph I) (encodedState I) q.modulus q.primeLower.le q.positive
    (cutoff18 m) q.cutoffPositive q.cutoffBound
    (6*longThreshold18 m) (delta18 m) (6*longThreshold18 m)
    localReady.quietE localReady.quietD (le_refl _)
    (by have h:=q.thresholds; omega) q.loadScale localReady.abundance localReady.sparse
  refine ⟨seed,chosen,member,size,?_⟩
  refine ⟨q.positive,?_,lt_of_lt_of_le (by decide : 0<16) q.qLower,?_,?_,q.margin,mass,cap⟩
  · exact div_pos (by exact_mod_cast q.cutoffPositive) (by exact_mod_cast hp)
  · intro r hr
    exact (good_family_subset17 _ _ hp _ seed _ r hr).1
  · intro r hr
    exact good_family_marked_sample17 _ _ hp _ seed _ r hr

end SmallDiameterColoring.D3C65.Gain.Phase18
