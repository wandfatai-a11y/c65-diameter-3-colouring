import SmallDiameterColoring.C65GlobalWork18
import SmallDiameterColoring.C65SolverBudgets18

namespace SmallDiameterColoring.D3C65.Solver18
open Exec D3 Parameters18 Analysis18
open SmallDiameterColoring.D3C65.Analysis
noncomputable section

theorem concrete_event_work_bound18 :
    ∃K : ℝ,0<K ∧ ∀fuel p,Admissible18 p → p.measure<fuel →
      (eventWork18 fuel p:ℝ)≤K*((p.measure:ℝ)+1)*weight globalExponent18 p.measure := by
  apply event_bound_of_conservation18
  intro p hp bs computed
  exact expansion_mass_bound18 p hp bs computed

def articleEvents18 {n : Nat} (G : EGraph n) (s : State n) : Nat :=
  let t := saturate G s
  1+eventWork18 (mu t+1) ⟨n,G,t⟩

theorem article_event_bound18 :
    ∃K : ℝ,0<K ∧ ∀{n : Nat} (G : EGraph n) (s : State n),
      DiameterAtMostThree (simpleOf G) →
      (articleEvents18 G s:ℝ)≤K*((articleMeasure18 G s:ℝ)+1)*
        weight globalExponent18 (articleMeasure18 G s) := by
  obtain ⟨K,kp,bound⟩ := concrete_event_work_bound18
  refine ⟨K+2,by linarith,?_⟩
  intro n G s hd
  let t := saturate G s
  have parent := potential_one18 (mu t)
  have factor : 1≤((mu t:ℝ)+1)*weight globalExponent18 (mu t) :=
    one_le_mul_of_one_le_of_one_le
      (by have hn : (0:ℝ)≤mu t := Nat.cast_nonneg _; linarith) parent
  by_cases hr : reject t=false
  · have work := bound (mu t+1) ⟨n,G,t⟩ ⟨hd,(saturate_spec G s).1,hr⟩ (by simp [Problem18.measure])
    change (eventWork18 (mu t+1) ⟨n,G,t⟩:ℝ)≤K*((mu t:ℝ)+1)*weight globalExponent18 (mu t) at work
    change ((1+eventWork18 (mu t+1) ⟨n,G,t⟩:Nat):ℝ)≤
      (K+2)*((mu t:ℝ)+1)*weight globalExponent18 (mu t)
    push_cast
    nlinarith
  · have rejected : reject t=true := by cases eq : reject t <;> simp_all
    have result : eventWork18 (mu t+1) ⟨n,G,t⟩=1 := by simp [eventWork18,rejected]
    change ((1+eventWork18 (mu t+1) ⟨n,G,t⟩:Nat):ℝ)≤
      (K+2)*((mu t:ℝ)+1)*weight globalExponent18 (mu t)
    rw [result]
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat]
    nlinarith

theorem article_vertex_event_bound18 :
    ∃K : ℝ,0<K ∧ ∀{nv : Nat} (G : EGraph nv) (s : State nv),
      DiameterAtMostThree (simpleOf G) →
      (articleEvents18 G s:ℝ)≤K*((nv:ℝ)+1)*weight globalExponent18 (articleMeasure18 G s) := by
  obtain ⟨K,kp,bound⟩ := article_event_bound18
  refine ⟨K,kp,?_⟩
  intro nv G s hd
  have measure : (articleMeasure18 G s:ℝ)≤nv := by
    exact_mod_cast SmallDiameterColoring.D2.mu_le_vertices (saturate G s)
  exact (bound G s hd).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : (articleMeasure18 G s:ℝ)+1≤(nv:ℝ)+1) kp.le)
    (weight_pos globalExponent18 _).le)

end
end SmallDiameterColoring.D3C65.Solver18
