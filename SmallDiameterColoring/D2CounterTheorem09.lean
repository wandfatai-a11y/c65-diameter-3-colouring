import SmallDiameterColoring.GlobalCounterBound09
import SmallDiameterColoring.NodePolynomial09

namespace SmallDiameterColoring
namespace Sampling

attribute [local irreducible] compositionM0 certifiedModuli

theorem outerPolynomial09_monomial (n : Nat) : outerPolynomial09 n≤2*10^100*(n+2)^12 := by
  have hp := nodePolynomial09_monomial n
  have hsmall : Exec.totalPolynomial n+muBudget09 n+n*(10*n+17)+20≤10^100*(n+2)^12 := by
    rw [Exec.totalPolynomial_expansion]
    unfold muBudget09
    ring_nf
    omega
  unfold outerPolynomial09
  nlinarith

noncomputable section

theorem d2_counter_monomial09 :
    ∃ B : ℝ, 0<B ∧ ∀ {n : Nat} (g : Exec.EGraph n) (s : Exec.State n),
      s.length≤3*n → s.Nodup → g.edges.length≤n*n →
      ((articleMaterializedC g s).2 : ℝ)≤B*(n+2 : ℝ)^12*
        Recurrence.weight (constantC09+2) (articleInitialMeasure g s) := by
  obtain ⟨B,hB,hbound⟩ := articleMaterializedC_subexponential09
  refine ⟨4*(10 : ℝ)^100*B,by positivity,?_⟩
  intro n g s hs hn he
  have hb := hbound g s hs hn he
  have hp := Nat.cast_le (α := ℝ).mpr (outerPolynomial09_monomial n)
  have hw : 0≤Recurrence.weight (constantC09+2) (articleInitialMeasure g s) := by
    exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have hscale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (le_of_lt hB)) hw
  push_cast at hscale ⊢
  nlinarith

-- This is an unconditional bound on the concrete declared operational counter.
-- A simulation of its primitives by a RAM/bit model is a separate obligation.
theorem d2_counter_correctness09 :
    ∃ B : ℝ, 0<B ∧ ∀ {n : Nat} (g : Exec.EGraph n) (s : Exec.State n),
      s.length≤3*n → s.Nodup → g.edges.length≤n*n → Exec.DiameterTwo g →
      ((articleMaterializedC g s).1=(articleSolve g s).map (fun f => (List.finRange n).map f)) ∧
      ((articleSolveC g s).1=none ↔ ¬∃ f, Valid g.graph (Exec.sem s) f) ∧
      (∀ f, (articleSolveC g s).1=some f → Valid g.graph (Exec.sem s) (TwoSAT.eraseColoring f)) ∧
      ((articleMaterializedC g s).2 : ℝ)≤B*(n+2 : ℝ)^12*
        Recurrence.weight (constantC09+2) (articleInitialMeasure g s) := by
  obtain ⟨B,hB,hbound⟩ := d2_counter_monomial09
  refine ⟨B,hB,?_⟩
  intro n g s hs hn he hd
  have hspec := articleSolveC_spec g s hd
  exact ⟨articleMaterializedC_value g s,hspec.2,hspec.1,hbound g s hs hn he⟩

end
end Sampling
end SmallDiameterColoring
