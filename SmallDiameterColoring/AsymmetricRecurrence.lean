import SmallDiameterColoring.RealRecurrence

namespace SmallDiameterColoring
namespace Recurrence

noncomputable section

def delta (C measure : ℝ) : ℝ := 1-(2 : ℝ)^(-C*cubeRoot measure/(3*measure))

theorem cubeRoot_one_le (measure : ℝ) (hm : 1 ≤ measure) : 1 ≤ cubeRoot measure := by
  have hh := cubeRoot_mono (x := 1) (by norm_num) hm
  simpa [cubeRoot] using hh

theorem short_weight_factor (C measure drop : ℝ) (hC : 0 ≤ C) (hm : 0 < measure)
    (hd : 1 ≤ drop) (hupper : drop ≤ measure) :
    weight C (measure-drop) ≤ (1-delta C measure)*weight C measure := by
  have hconc := cubeRoot_concavity_drop measure drop hm (by linarith) hupper
  have hgain : cubeRoot measure/(3*measure) ≤ cubeRoot measure-cubeRoot (measure-drop) := by
    apply le_trans _ hconc
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 3*measure)
    nlinarith [cubeRoot_nonneg measure (le_of_lt hm)]
  have hh := weight_drop C measure drop (cubeRoot measure/(3*measure)) hC hgain
  simpa [delta,div_eq_mul_inv,mul_assoc] using hh

theorem long_root_drop (measure drop ell : ℝ) (hm : 0 < measure) (hd0 : 0 ≤ drop)
    (hd : drop ≤ measure) (hell : 0 ≤ ell) (hdegree : ell^3*measure^2 ≤ 27*drop^3) :
    ell/9 ≤ cubeRoot measure-cubeRoot (measure-drop) := by
  have hq := cubeRoot_nonneg measure (le_of_lt hm)
  have hq3 := cubeRoot_cube measure (le_of_lt hm)
  have h6 : ((cubeRoot measure)^2)^3 = measure^2 := by
    calc
      _ = ((cubeRoot measure)^3)^2 := by ring
      _ = measure^2 := by rw [hq3]
  have hpower : (ell*(cubeRoot measure)^2/3)^3 ≤ drop^3 := by
    have he : (ell*(cubeRoot measure)^2/3)^3 = ell^3*measure^2/27 := by
      rw [div_pow,mul_pow,h6]
      norm_num
    rw [he]
    linarith
  have hbound : ell*(cubeRoot measure)^2/3 ≤ drop :=
    (pow_le_pow_iff_left₀ (by positivity) hd0 (by decide : 3 ≠ 0)).mp hpower
  have hprod := mul_le_mul_of_nonneg_left hbound hq
  have hconc := cubeRoot_concavity_drop measure drop hm hd0 hd
  apply le_trans _ hconc
  apply (le_div_iff₀ (by positivity : 0 < 3*measure)).mpr
  nlinarith

theorem long_weight_factor (C measure drop ell : ℝ) (hC : 0 ≤ C) (hm : 0 < measure)
    (hd0 : 0 ≤ drop) (hd : drop ≤ measure) (hell : 0 ≤ ell)
    (hdegree : ell^3*measure^2 ≤ 27*drop^3) :
    weight C (measure-drop) ≤ (2 : ℝ)^(-C*ell/9)*weight C measure := by
  simpa [div_eq_mul_inv,mul_assoc] using weight_drop C measure drop (ell/9) hC
    (long_root_drop measure drop ell hm hd0 hd hell hdegree)

theorem delta_lower (C measure : ℝ) (hC : 3 ≤ C) (hm : 1 ≤ measure) :
    1/(2*measure) ≤ delta C measure := by
  have hm0 : 0 < measure := by linarith
  have hq := cubeRoot_one_le measure hm
  have ht : 1/measure ≤ C*cubeRoot measure/(3*measure) := by
    apply (div_le_div_iff₀ hm0 (by positivity : 0 < 3*measure)).mpr
    have hmul : 3 ≤ C*cubeRoot measure := by nlinarith
    nlinarith
  have hmono : (2 : ℝ)^(-C*cubeRoot measure/(3*measure)) ≤ (2 : ℝ)^(-(1/measure)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    simpa only [neg_div,neg_mul] using neg_le_neg ht
  have hb := rpow_one_add_le_one_add_mul_self (s := -(1/2 : ℝ)) (by norm_num)
    (p := 1/measure) (by positivity) (by apply (div_le_one hm0).mpr; exact hm)
  have he : (1+ -(1/2 : ℝ))^(1/measure) = (2 : ℝ)^(-(1/measure)) := by
    rw [show (1+ -(1/2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num]
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [he] at hb
  unfold delta
  have hf : (1/measure)*(-(1/2 : ℝ)) = -(1/(2*measure)) := by field_simp; ring
  rw [hf] at hb
  linarith

theorem long_slack (C measure ell : ℝ) (hC : 27 ≤ C) (hm : 1 ≤ measure)
    (hell : 1 ≤ ell) (hscale : measure ≤ (2 : ℝ)^ell) :
    (2 : ℝ)^(-C*ell/9) ≤ delta C measure/2 := by
  have hm0 : 0 < measure := by linarith
  have hpow := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ell
  have hlow := delta_lower C measure (by linarith) hm
  have hratio : (2 : ℝ)^(-ell)/2 ≤ delta C measure := by
    have hh : 1/(2*((2 : ℝ)^ell)) ≤ 1/(2*measure) := by
      apply one_div_le_one_div_of_le (by positivity : 0 < 2*measure)
      linarith
    have he : (2 : ℝ)^(-ell)/2 = 1/(2*((2 : ℝ)^ell)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
      ring
    rw [he]
    exact hh.trans hlow
  have hmono : (2 : ℝ)^(-C*ell/9) ≤ (2 : ℝ)^(-ell-2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
  have he : (2 : ℝ)^(-ell-2) = (2 : ℝ)^(-ell)/4 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [he] at hmono
  linarith

theorem weight_pays_linear (C measure : ℝ) (hC : 5 ≤ C) (hm : 1 ≤ measure) :
    4*measure ≤ weight C measure := by
  have hq := cubeRoot_one_le measure hm
  have hq0 := cubeRoot_nonneg measure (by linarith)
  have hq3 := cubeRoot_cube measure (by linarith)
  have hb := one_add_mul_self_le_rpow_one_add (s := (1 : ℝ)) (by norm_num) hq
  norm_num at hb
  have hc : measure ≤ ((2 : ℝ)^cubeRoot measure)^3 := by
    calc
      measure = (cubeRoot measure)^3 := hq3.symm
      _ ≤ ((2 : ℝ)^cubeRoot measure)^3 := pow_le_pow_left₀ hq0 (by linarith) 3
  have hexp : (2 : ℝ)^(2+3*cubeRoot measure) = 4*((2 : ℝ)^cubeRoot measure)^3 := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (cubeRoot measure) 3]
    norm_num
    congr 1 <;> ring
  have hh : (2 : ℝ)^(2+3*cubeRoot measure) ≤ weight C measure := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
  rw [hexp] at hh
  linarith

theorem b2_direct_slack (C measure : ℝ) (hC : 5 ≤ C) (hm : 1 ≤ measure) :
    1 ≤ (delta C measure/2)*weight C measure := by
  have hweight := weight_pays_linear C measure hC hm
  have hdelta := delta_lower C measure (by linarith) hm
  have hwpos : 0 < weight C measure := Real.rpow_pos_of_pos (by norm_num) _
  have hm0 : 0 < measure := by linarith
  have hsmall : 1/(4*measure) ≤ delta C measure/2 := by
    convert div_le_div_of_nonneg_right hdelta (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> field_simp [ne_of_gt hm0] <;> ring
  have hh := mul_le_mul_of_nonneg_right hsmall (le_of_lt hwpos)
  have hlow : 1 ≤ 1/(4*measure)*weight C measure := by
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ (by positivity : 0 < 4*measure)).mpr (by simpa using hweight)
  exact hlow.trans hh

end
end Recurrence
end SmallDiameterColoring
