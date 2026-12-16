import SmallDiameterColoring.C65FixedOverhead19
import SmallDiameterColoring.C65InputBounds20

namespace SmallDiameterColoring.D3C65.Analysis20
open Exec Solver18 Ordinary19 Analysis Analysis18 Analysis19 InputBounds20
noncomputable section

/-- The full search envelope, including unvisited siblings, is used here.
No converse to the short-circuit observed-counter inequality is required. -/
theorem full_event_overhead20 (A : ℝ) (hA : 0≤A) (d k : Nat) :
    ∃K : ℝ,0<K ∧ ∀(p : Problem18), Canonical19 p →
      D3.DiameterAtMostThree (D3.simpleOf p.graph) →
      A*(inputSize18 p+100:ℝ)^d*((articleEvents18 p.graph p.state:ℝ)+1)^k≤
        K*(p.vertices+100:ℝ)^(2*d+k)*
          weight ((k:ℝ)*globalExponent18) (articleMeasure18 p.graph p.state) := by
  obtain ⟨B,bp,eventBound⟩:=article_vertex_event_bound18
  refine ⟨(A+1)*(B+1)^k,overhead_coefficient_positive19 A B hA bp.le k,?_⟩
  intro p hc hd
  have small:=input_size_canonical20 p hc
  have padding : ∀a b : Nat,a≤(b+5)^2 → a+100≤(b+100)^2 := by
    intro a b h
    nlinarith only [h,Nat.zero_le b]
  have pad:inputSize18 p+100≤(p.vertices+100)^2:=padding _ _ small
  have realpad:(inputSize18 p+100:ℝ)≤(p.vertices+100:ℝ)^2:=by exact_mod_cast pad
  have power:=pow_le_pow_left₀ (by positivity : (0:ℝ)≤ inputSize18 p+100) realpad d
  have initial:A*(inputSize18 p+100:ℝ)^d*((articleEvents18 p.graph p.state:ℝ)+1)^k≤
      A*(p.vertices+100:ℝ)^(2*d)*((articleEvents18 p.graph p.state:ℝ)+1)^k:=by
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left power hA) (by positivity)
  have hT:(articleEvents18 p.graph p.state:ℝ)≤
      B*((p.vertices+98:Nat)+2:ℝ)^1*weight globalExponent18 (articleMeasure18 p.graph p.state):=by
    apply (eventBound p.graph p.state hd).trans
    simp only [pow_one]
    apply mul_le_mul_of_nonneg_right _ (weight_pos _ _).le
    apply mul_le_mul_of_nonneg_left _ bp.le
    exact_mod_cast (show p.vertices+1≤p.vertices+98+2 by omega)
  have outside:=fixed_polynomial_overhead19 A B globalExponent18 hA
    (by norm_num [globalExponent18]) 1 (2*d) k (p.vertices+98)
    (articleMeasure18 p.graph p.state) (articleEvents18 p.graph p.state) hT
  exact initial.trans (by simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.one_mul,
    add_assoc,show (98:ℝ)+2=100 by norm_num] using outside)

/-- A natural operational bound can be absorbed once, outside the entire run. -/
theorem full_run_absorption20 (A d k : Nat) :
    ∃K : ℝ,0<K ∧ ∀(p : Problem18), Canonical19 p →
      D3.DiameterAtMostThree (D3.simpleOf p.graph) → ∀U : Nat,
      U≤A*(inputSize18 p+100)^d*(articleEvents18 p.graph p.state+1)^k →
      (U:ℝ)≤K*(p.vertices+100:ℝ)^(2*d+k)*
        weight ((k:ℝ)*globalExponent18) (articleMeasure18 p.graph p.state) := by
  obtain ⟨K,kp,bound⟩:=full_event_overhead20 (A:ℝ) (Nat.cast_nonneg _) d k
  refine ⟨K,kp,?_⟩
  intro p hc hd U hu
  have cast:(U:ℝ)≤(A:ℝ)*(inputSize18 p+100:ℝ)^d*
      ((articleEvents18 p.graph p.state:ℝ)+1)^k:=by exact_mod_cast hu
  exact cast.trans (bound p hc hd)

end
end SmallDiameterColoring.D3C65.Analysis20
