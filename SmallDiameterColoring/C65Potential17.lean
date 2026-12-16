import SmallDiameterColoring.RealRecurrence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace SmallDiameterColoring.D3C65.Analysis

noncomputable section

def logTwo (m : ℝ) : ℝ := Real.log (m+2)/Real.log 2
def psi (m : ℝ) : ℝ := Real.sqrt (m*logTwo m)
def weight (A m : ℝ) : ℝ := (2 : ℝ)^(A*psi m)

theorem logTwo_pos {m : ℝ} (hm : 0 ≤ m) : 0 < logTwo m := by
  unfold logTwo
  exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))

theorem logTwo_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : logTwo a ≤ logTwo b := by
  unfold logTwo
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
    (Real.log_pos (by norm_num : (1 : ℝ)<2)).le

theorem psi_nonneg (m : ℝ) : 0 ≤ psi m := Real.sqrt_nonneg _

theorem psi_square {m : ℝ} (hm : 0 ≤ m) : psi m^2=m*logTwo m := by
  exact Real.sq_sqrt (mul_nonneg hm (logTwo_pos hm).le)

theorem psi_pos {m : ℝ} (hm : 0 < m) : 0 < psi m := by
  exact Real.sqrt_pos.2 (mul_pos hm (logTwo_pos hm.le))

theorem psi_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : psi a ≤ psi b := by
  apply Real.sqrt_le_sqrt
  exact mul_le_mul hab (logTwo_mono ha hab) (logTwo_pos ha).le (ha.trans hab)

-- L13: logarithmic monotonicity suffices; no differentiation is assumed.
theorem psi_finite_drop {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (htm : t ≤ m) :
    psi m*t/(2*m) ≤ psi m-psi (m-t) := by
  have hm' := hm.le
  have hs := psi_square hm'
  have hr := psi_square (show 0 ≤ m-t by linarith)
  have hl := logTwo_mono (show 0 ≤ m-t by linarith) (show m-t ≤ m by linarith)
  have prod := mul_le_mul_of_nonneg_left hl (show 0 ≤ m-t by linarith)
  have gap : t*logTwo m ≤ 2*psi m*(psi m-psi (m-t)) := by
    nlinarith [sq_nonneg (psi m-psi (m-t))]
  have scaled := mul_le_mul_of_nonneg_left gap (psi_nonneg m)
  have cancel : logTwo m*(psi m*t) ≤ logTwo m*(2*m*(psi m-psi (m-t))) := by
    calc
      logTwo m*(psi m*t) = psi m*(t*logTwo m) := by ring
      _ ≤ psi m*(2*psi m*(psi m-psi (m-t))) := scaled
      _ = 2*(psi m)^2*(psi m-psi (m-t)) := by ring
      _ = logTwo m*(2*m*(psi m-psi (m-t))) := by rw [hs]; ring
  have bound := (mul_le_mul_left (logTwo_pos hm')).mp cancel
  exact (div_le_iff₀ (by positivity : 0 < 2*m)).mpr (by nlinarith [bound])

theorem psi_fractional_drop {m eta : ℝ} (hm : 0 ≤ m) (he : 0 ≤ eta) (he1 : eta ≤ 1) :
    psi ((1-eta)*m) ≤ Real.sqrt (1-eta)*psi m := by
  have rnon : 0 ≤ (1-eta)*m := mul_nonneg (by linarith) hm
  have rle : (1-eta)*m ≤ m := by nlinarith
  have logle := logTwo_mono rnon rle
  calc
    psi ((1-eta)*m) ≤ Real.sqrt (((1-eta)*m)*logTwo m) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left logle rnon)
    _ = Real.sqrt (1-eta)*psi m := by
      rw [psi,←Real.sqrt_mul (by linarith : 0 ≤ 1-eta)]
      congr 1
      ring

theorem weight_pos (A m : ℝ) : 0 < weight A m := Real.rpow_pos_of_pos (by norm_num) _

theorem weight_drop {A m t gain : ℝ} (hA : 0 ≤ A)
    (hg : gain ≤ psi m-psi (m-t)) :
    weight A (m-t) ≤ (2 : ℝ)^(-A*gain)*weight A m := by
  unfold weight
  rw [←Real.rpow_add (by norm_num : (0 : ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  nlinarith

-- A phase counts all exits (including contradictory terminals). Its local
-- exponential multiplicity is absorbed once, not once per recursive child.
theorem macro_weight_budget {A B m eta : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A)
    (he : 0 ≤ eta) (he1 : eta ≤ 1) (pay : B ≤ A*(1-Real.sqrt (1-eta))) :
    (2 : ℝ)^(B*psi m)*weight A ((1-eta)*m) ≤ weight A m := by
  unfold weight
  rw [←Real.rpow_add (by norm_num : (0 : ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have frac := mul_le_mul_of_nonneg_left (psi_fractional_drop hm he he1) hA
  have paid := mul_le_mul_of_nonneg_right pay (psi_nonneg m)
  nlinarith

end
end SmallDiameterColoring.D3C65.Analysis
