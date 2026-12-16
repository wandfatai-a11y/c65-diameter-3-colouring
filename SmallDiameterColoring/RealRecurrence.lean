import SmallDiameterColoring.RecurrenceInputs
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SmallDiameterColoring
namespace Recurrence

noncomputable section

def cubeRoot (x : ℝ) : ℝ := x ^ (1 / (3 : ℝ))
def weight (C x : ℝ) : ℝ := (2 : ℝ) ^ (C*cubeRoot x)

theorem cubeRoot_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ cubeRoot x := Real.rpow_nonneg hx _

theorem cubeRoot_cube (x : ℝ) (hx : 0 ≤ x) : (cubeRoot x)^3 = x := by
  unfold cubeRoot
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem cubeRoot_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : cubeRoot x ≤ cubeRoot y :=
  Real.rpow_le_rpow hx hxy (by norm_num)

theorem cubeRoot_concavity_drop (measure drop : ℝ) (hm : 0 < measure)
    (_hd0 : 0 ≤ drop) (hd : drop ≤ measure) :
    cubeRoot measure*drop/(3*measure) ≤ cubeRoot measure-cubeRoot (measure-drop) := by
  let x := cubeRoot measure
  let y := cubeRoot (measure-drop)
  have hx : 0 ≤ x := cubeRoot_nonneg _ (le_of_lt hm)
  have hy : 0 ≤ y := cubeRoot_nonneg _ (by linarith)
  have hx3 : x^3 = measure := cubeRoot_cube _ (le_of_lt hm)
  have hy3 : y^3 = measure-drop := cubeRoot_cube _ (by linarith)
  have hpoly : x^3-y^3 ≤ 3*x^2*(x-y) := by
    have hn : 0 ≤ (x-y)^2*(2*x+y) := mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith
  apply (div_le_iff₀ (by positivity : 0 < 3*measure)).mpr
  have hh : x*drop ≤ x*(3*x^2*(x-y)) := mul_le_mul_of_nonneg_left (by nlinarith [hpoly]) hx
  have he : x*(3*x^2*(x-y)) = 3*measure*(x-y) := by rw [← hx3]; ring
  simpa only [he,mul_comm (3*measure)] using hh

theorem weight_drop (C measure drop gain : ℝ) (hC : 0 ≤ C)
    (hgain : gain ≤ cubeRoot measure-cubeRoot (measure-drop)) :
    weight C (measure-drop) ≤ (2 : ℝ)^(-C*gain)*weight C measure := by
  unfold weight
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  nlinarith

theorem b1_root_drop (measure drop : ℝ) (hm : 0 < measure) (hd0 : 0 ≤ drop)
    (hd : drop ≤ measure) (hdegree : measure^2 ≤ drop^3) :
    1/3 ≤ cubeRoot measure-cubeRoot (measure-drop) := by
  have hq := cubeRoot_nonneg measure (le_of_lt hm)
  have hq3 := cubeRoot_cube measure (le_of_lt hm)
  have hpow : ((cubeRoot measure)^2)^3 ≤ drop^3 := by nlinarith [sq_nonneg measure]
  have hqd : (cubeRoot measure)^2 ≤ drop := (pow_le_pow_iff_left₀ (sq_nonneg _) hd0 (by decide : 3 ≠ 0)).mp hpow
  have hprod := mul_le_mul_of_nonneg_left hqd hq
  have hmean : (1 : ℝ)/3 ≤ cubeRoot measure*drop/(3*measure) := by
    apply (le_div_iff₀ (by positivity : 0 < 3*measure)).mpr
    nlinarith
  exact hmean.trans (cubeRoot_concavity_drop measure drop hm hd0 hd)

theorem b1_weight_factor (C measure drop : ℝ) (hC : 0 ≤ C) (hm : 0 < measure)
    (hd0 : 0 ≤ drop) (hd : drop ≤ measure) (hdegree : measure^2 ≤ drop^3) :
    weight C (measure-drop) ≤ (2 : ℝ)^(-C/3)*weight C measure := by
  simpa [div_eq_mul_inv] using weight_drop C measure drop (1/3) hC
    (b1_root_drop measure drop hm hd0 hd hdegree)

theorem final_weight_factor (C measure drop : ℝ) (hC : 0 ≤ C) (hm : 0 < measure)
    (hd : drop ≤ measure) (hprogress : measure ≤ 32*drop) :
    weight C (measure-drop) ≤ (2 : ℝ)^(-C*cubeRoot measure/96)*weight C measure := by
  have hd0 : 0 ≤ drop := by linarith
  have hdrop := cubeRoot_concavity_drop measure drop hm hd0 hd
  have hgain : cubeRoot measure/96 ≤ cubeRoot measure-cubeRoot (measure-drop) := by
    apply le_trans _ hdrop
    apply (le_div_iff₀ (by positivity : 0 < 3*measure)).mpr
    have hh := mul_le_mul_of_nonneg_left hprogress (cubeRoot_nonneg measure (le_of_lt hm))
    nlinarith
  simpa [div_eq_mul_inv,mul_assoc] using weight_drop C measure drop (cubeRoot measure/96) hC hgain

end

end Recurrence
end SmallDiameterColoring

