import SmallDiameterColoring.C65FixedOverhead19
import SmallDiameterColoring.C65GainGlobalBound18

namespace SmallDiameterColoring.D3C65.Gain.Analysis21
open Analysis Analysis18 Analysis19
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-- Absorption for the complete Gain event envelope, including unvisited
siblings. This does not infer an operational cost from a return-value identity. -/
theorem gain_full_event_overhead21 (A : ℝ) (hA : 0≤A) (d k : Nat) :
    ∃K : ℝ,0<K ∧ ∀{n : Nat} (I : Instance n),
      D3.DiameterAtMostThree (strongShadow I) →
      A*(n+100:ℝ)^d*((Solver18.articleEvents18 I:ℝ)+1)^k≤
        K*(n+100:ℝ)^(d+k)*weight ((k:ℝ)*globalExponent18) (Solver18.articleMeasure18 I) := by
  obtain ⟨B,bp,eventBound⟩:=Solver18.article_vertex_event_bound18
  refine ⟨(A+1)*(B+1)^k,overhead_coefficient_positive19 A B hA bp.le k,?_⟩
  intro n I hd
  have hT:(Solver18.articleEvents18 I:ℝ)≤
      B*((n+98:Nat)+2:ℝ)^1*weight globalExponent18 (Solver18.articleMeasure18 I) := by
    apply (eventBound I hd).trans
    simp only [pow_one]
    apply mul_le_mul_of_nonneg_right _ (weight_pos _ _).le
    apply mul_le_mul_of_nonneg_left _ bp.le
    exact_mod_cast (show n+1≤n+98+2 by omega)
  have outside:=fixed_polynomial_overhead19 A B globalExponent18 hA
    (by norm_num [globalExponent18]) 1 d k (n+98) (Solver18.articleMeasure18 I)
    (Solver18.articleEvents18 I) hT
  simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.one_mul,add_assoc,
    show (98:ℝ)+2=100 by norm_num] using outside

/-- The operational hypothesis must be established for the actual closed run
before applying this once to its whole cost. -/
theorem gain_full_run_absorption21 (A d k : Nat) :
    ∃K : ℝ,0<K ∧ ∀{n : Nat} (I : Instance n),
      D3.DiameterAtMostThree (strongShadow I) → ∀U : Nat,
      U≤A*(n+100)^d*(Solver18.articleEvents18 I+1)^k →
      (U:ℝ)≤K*(n+100:ℝ)^(d+k)*weight ((k:ℝ)*globalExponent18) (Solver18.articleMeasure18 I) := by
  obtain ⟨K,kp,bound⟩:=gain_full_event_overhead21 (A:ℝ) (Nat.cast_nonneg _) d k
  refine ⟨K,kp,?_⟩
  intro n I hd U hu
  have cast:(U:ℝ)≤(A:ℝ)*(n+100:ℝ)^d*((Solver18.articleEvents18 I:ℝ)+1)^k:=by exact_mod_cast hu
  exact cast.trans (bound I hd)

end
end SmallDiameterColoring.D3C65.Gain.Analysis21
