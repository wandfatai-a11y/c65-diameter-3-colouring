import SmallDiameterColoring.C65ObservedSearch18
import SmallDiameterColoring.C65GainObserved18

namespace SmallDiameterColoring.D3C65.Analysis19
open Analysis Analysis18
noncomputable section

theorem weight_nat_power19 (C : ℝ) (m k : Nat) :
    (weight C m)^k=weight ((k:ℝ)*C) m := by
  unfold weight
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  congr 1
  ring

/-- This theorem changes the potential itself to the diameter-three Ψ.
    Its cost hypothesis is explicit: it is not an operational simulation. -/
theorem fixed_polynomial_overhead19 (A B C : ℝ) (hA : 0≤A) (hC : 0≤C)
    (p d k n m T : Nat)
    (hT : (T:ℝ)≤B*(n+2:ℝ)^p*weight C m) :
    A*(n+2:ℝ)^d*((T:ℝ)+1)^k≤
      ((A+1)*(B+1)^k)*(n+2:ℝ)^(d+p*k)*weight ((k:ℝ)*C) m := by
  have hN : (1:ℝ)≤n+2 := by exact_mod_cast (show 1≤n+2 by omega)
  have hW : 1≤weight C m := by
    unfold weight
    exact Real.one_le_rpow (by norm_num) (mul_nonneg hC (psi_nonneg _))
  have hpoly : 1≤(n+2:ℝ)^p*weight C m :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) hW
  have hbase : (T:ℝ)+1≤(B+1)*(n+2:ℝ)^p*weight C m := by nlinarith
  have hpower := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(T:ℝ)+1) hbase k
  calc
    A*(n+2:ℝ)^d*((T:ℝ)+1)^k≤
        (A+1)*(n+2:ℝ)^d*((B+1)*(n+2:ℝ)^p*weight C m)^k := by
      apply mul_le_mul _ hpower (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith : A≤A+1) (by positivity)
    _ = ((A+1)*(B+1)^k)*(n+2:ℝ)^(d+p*k)*weight ((k:ℝ)*C) m := by
      rw [←weight_nat_power19 C m k,pow_add,pow_mul]
      simp only [mul_pow]
      ring

theorem overhead_coefficient_positive19 (A B : ℝ) (hA : 0≤A) (hB : 0≤B) (k : Nat) :
    0<(A+1)*(B+1)^k := by positivity

/-- A single outside factor suffices for any fixed polynomial overhead.
    No per-recursion-level polynomial is introduced. -/
theorem ordinary_event_overhead19 (A : ℝ) (hA : 0≤A) (d k : Nat) :
    ∃K : ℝ,0<K ∧ ∀{nv n : Nat} (G : Exec.EGraph nv) (s : Exec.State nv),
      D3.DiameterAtMostThree (D3.simpleOf G) → nv≤n →
      A*(n+2:ℝ)^d*((Solver18.articleObserved18 G s).2+1:ℝ)^k≤
        K*(n+2:ℝ)^(d+k)*weight ((k:ℝ)*globalExponent18) (Solver18.articleMeasure18 G s) := by
  obtain ⟨B,bp,bound⟩ := Solver18.article_observed_event_bound18
  refine ⟨(A+1)*(B+1)^k,overhead_coefficient_positive19 A B hA bp.le k,?_⟩
  intro nv n G s hd hn
  have hnv : (nv:ℝ)+1≤n+2 := by exact_mod_cast (show nv+1≤n+2 by omega)
  have hT : ((Solver18.articleObserved18 G s).2:ℝ)≤
      B*(n+2:ℝ)^1*weight globalExponent18 (Solver18.articleMeasure18 G s) := by
    exact (bound G s hd).trans (by
      simpa only [pow_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnv bp.le) (weight_pos _ _).le)
  simpa only [Nat.cast_add,Nat.cast_one,Nat.one_mul] using
    fixed_polynomial_overhead19 A B globalExponent18 hA (by norm_num [globalExponent18])
      1 d k n (Solver18.articleMeasure18 G s) (Solver18.articleObserved18 G s).2 hT

theorem gain_event_overhead19 (A : ℝ) (hA : 0≤A) (d k : Nat) :
    ∃K : ℝ,0<K ∧ ∀{nv n : Nat} (I : Gain.Instance nv),
      D3.DiameterAtMostThree (Gain.strongShadow I) → nv≤n →
      A*(n+2:ℝ)^d*((Gain.Solver18.articleObserved18 I).2+1:ℝ)^k≤
        K*(n+2:ℝ)^(d+k)*weight ((k:ℝ)*globalExponent18) (Gain.Solver18.articleMeasure18 I) := by
  obtain ⟨B,bp,bound⟩ := Gain.Solver18.article_observed_event_bound18
  refine ⟨(A+1)*(B+1)^k,overhead_coefficient_positive19 A B hA bp.le k,?_⟩
  intro nv n I hd hn
  have hnv : (nv:ℝ)+1≤n+2 := by exact_mod_cast (show nv+1≤n+2 by omega)
  have hT : ((Gain.Solver18.articleObserved18 I).2:ℝ)≤
      B*(n+2:ℝ)^1*weight globalExponent18 (Gain.Solver18.articleMeasure18 I) := by
    exact (bound I hd).trans (by
      simpa only [pow_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnv bp.le) (weight_pos _ _).le)
  simpa only [Nat.cast_add,Nat.cast_one,Nat.one_mul] using
    fixed_polynomial_overhead19 A B globalExponent18 hA (by norm_num [globalExponent18])
      1 d k n (Gain.Solver18.articleMeasure18 I) (Gain.Solver18.articleObserved18 I).2 hT

end
end SmallDiameterColoring.D3C65.Analysis19
