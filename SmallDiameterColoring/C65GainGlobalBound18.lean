import SmallDiameterColoring.C65GainGlobalWork18
import SmallDiameterColoring.C65GainSolverCorrect18

namespace SmallDiameterColoring.D3C65.Gain.Solver18
open Exec D3 Parameters18 Phase18 Analysis18
open SmallDiameterColoring.D3C65.Analysis
noncomputable section

def articleEvents18 {n : Nat} (I : Instance n) : Nat :=
  let t := close I
  1+eventWork18 ((ternarySet t).card+1) ⟨n,t⟩

theorem article_event_bound18 :
    ∃K : ℝ,0<K ∧ ∀{n : Nat} (I : Instance n),
      DiameterAtMostThree (strongShadow I) →
      (articleEvents18 I:ℝ)≤K*((articleMeasure18 I:ℝ)+1)*
        weight globalExponent18 (articleMeasure18 I) := by
  obtain ⟨K,kp,bound⟩ := concrete_event_work_bound18
  refine ⟨K+2,by linarith,?_⟩
  intro n I hd
  let t := close I
  have parent := SmallDiameterColoring.D3C65.Solver18.potential_one18 ((ternarySet t).card)
  have factor : 1≤(((ternarySet t).card:ℝ)+1)*weight globalExponent18 ((ternarySet t).card) :=
    one_le_mul_of_one_le_of_one_le
      (by have hn : (0:ℝ)≤(ternarySet t).card := Nat.cast_nonneg _; linarith) parent
  by_cases hr : rejected t=false
  · have work := bound ((ternarySet t).card+1) ⟨n,t⟩ ⟨(closed_initial_core18 I hd).1,(close_spec I).1,hr⟩ (by simp [Problem18.measure])
    change (eventWork18 ((ternarySet t).card+1) ⟨n,t⟩:ℝ)≤K*(((ternarySet t).card:ℝ)+1)*weight globalExponent18 ((ternarySet t).card) at work
    change ((1+eventWork18 ((ternarySet t).card+1) ⟨n,t⟩:Nat):ℝ)≤
      (K+2)*(((ternarySet t).card:ℝ)+1)*weight globalExponent18 ((ternarySet t).card)
    push_cast
    nlinarith
  · have rejected : rejected t=true := by cases eq : rejected t <;> simp_all
    have result : eventWork18 ((ternarySet t).card+1) ⟨n,t⟩=1 := by simp [eventWork18,rejected]
    change ((1+eventWork18 ((ternarySet t).card+1) ⟨n,t⟩:Nat):ℝ)≤
      (K+2)*(((ternarySet t).card:ℝ)+1)*weight globalExponent18 ((ternarySet t).card)
    rw [result]
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat]
    nlinarith

theorem article_vertex_event_bound18 :
    ∃K : ℝ,0<K ∧ ∀{nv : Nat} (I : Instance nv),
      DiameterAtMostThree (strongShadow I) →
      (articleEvents18 I:ℝ)≤K*((nv:ℝ)+1)*weight globalExponent18 (articleMeasure18 I) := by
  obtain ⟨K,kp,bound⟩ := article_event_bound18
  refine ⟨K,kp,?_⟩
  intro nv I hd
  have measure : (articleMeasure18 I:ℝ)≤nv := by
    have bound : articleMeasure18 I≤nv := by simpa only [articleMeasure18,Fintype.card_fin] using (Finset.card_le_univ (s:=ternarySet (close I)))
    exact_mod_cast bound
  exact (bound I hd).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : (articleMeasure18 I:ℝ)+1≤(nv:ℝ)+1) kp.le)
    (weight_pos globalExponent18 _).le)


end
end SmallDiameterColoring.D3C65.Gain.Solver18
