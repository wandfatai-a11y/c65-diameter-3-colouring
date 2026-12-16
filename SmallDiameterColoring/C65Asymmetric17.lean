import SmallDiameterColoring.C65Potential17
import SmallDiameterColoring.AsymmetricRecurrence

namespace SmallDiameterColoring.D3C65.Analysis
noncomputable section

def shortSlack (A m : ℝ) : ℝ := 1-(2:ℝ)^(-A*psi m/(2*m))

theorem logTwo_one_le {m : ℝ} (hm : 0≤m) : 1≤logTwo m := by
  unfold logTwo
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  simpa only [one_mul] using Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ)≤m+2)

theorem psi_dominates_cubeRoot {m : ℝ} (hm : 1≤m) : Recurrence.cubeRoot m≤psi m := by
  have rootOne := Recurrence.cubeRoot_one_le m hm
  have rootCube := Recurrence.cubeRoot_cube m (by linarith)
  have rootNonneg := Recurrence.cubeRoot_nonneg m (by linarith)
  have rootSquare : Recurrence.cubeRoot m^2≤m := by
    have product := mul_nonneg (sq_nonneg (Recurrence.cubeRoot m)) (show 0≤Recurrence.cubeRoot m-1 by linarith)
    nlinarith
  have psiSquare := psi_square (show 0≤m by linarith)
  have logBound := mul_le_mul_of_nonneg_left (logTwo_one_le (show 0≤m by linarith)) (show 0≤m by linarith)
  have sqBound : Recurrence.cubeRoot m^2≤psi m^2 := by nlinarith
  exact (pow_le_pow_iff_left₀ rootNonneg (psi_nonneg m) (by decide : 2≠0)).mp sqBound

theorem shortSlack_lower {A m : ℝ} (hA : 3≤A) (hm : 1≤m) : 1/(2*m)≤shortSlack A m := by
  have dominated := psi_dominates_cubeRoot hm
  have numerator : 0≤A*Recurrence.cubeRoot m := mul_nonneg (by linarith) (Recurrence.cubeRoot_nonneg _ (by linarith))
  have denominator : A*Recurrence.cubeRoot m/(3*m)≤A*Recurrence.cubeRoot m/(2*m) :=
    div_le_div_of_nonneg_left numerator (by positivity : 0<2*m) (by linarith : 2*m≤3*m)
  have gain := denominator.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left dominated (by linarith : 0≤A)) (by positivity : 0≤2*m))
  have exponential : (2:ℝ)^(-A*psi m/(2*m))≤(2:ℝ)^(-A*Recurrence.cubeRoot m/(3*m)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    simpa only [neg_div,neg_mul] using neg_le_neg gain
  have old := Recurrence.delta_lower A m hA hm
  unfold shortSlack Recurrence.delta at *
  linarith

theorem psi_weight_pays_linear {A m : ℝ} (hA : 5≤A) (hm : 1≤m) : 4*m≤weight A m := by
  have old := Recurrence.weight_pays_linear A m hA hm
  have bound : Recurrence.weight A m≤weight A m := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    exact mul_le_mul_of_nonneg_left (psi_dominates_cubeRoot hm) (by linarith)
  exact old.trans bound

theorem short_factor {A m t : ℝ} (hA : 0≤A) (hm : 0<m) (ht : 1≤t) (htm : t≤m) :
    weight A (m-t)≤(1-shortSlack A m)*weight A m := by
  have finite := psi_finite_drop hm (by linarith : 0≤t) htm
  have numerator : psi m≤psi m*t := by nlinarith [psi_nonneg m]
  have gain := (div_le_div_of_nonneg_right numerator (by positivity : 0≤2*m)).trans finite
  have factor := weight_drop hA gain
  simpa only [shortSlack,sub_sub_cancel,div_eq_mul_inv,mul_assoc] using factor

theorem two_logTwo {m : ℝ} (hm : 0≤m) : (2:ℝ)^(logTwo m)=m+2 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  unfold logTwo
  have cancel : Real.log 2*(Real.log (m+2)/Real.log 2)=Real.log (m+2) := by
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
  rw [cancel,Real.exp_log (by linarith : 0<m+2)]

theorem cubic_long_factor {A m t : ℝ} (hm : 0≤m)
    (gain : 3*logTwo m≤A*(psi m-psi (m-t))) :
    weight A (m-t)≤((m+2)^3)⁻¹*weight A m := by
  have factor : weight A (m-t)≤(2:ℝ)^(-3*logTwo m)*weight A m := by
    unfold weight
    rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    linarith
  have power : (2:ℝ)^(-3*logTwo m)=((m+2)^3)⁻¹ := by
    rw [show -3*logTwo m=-(logTwo m*(3:ℝ)) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    have cube : (2:ℝ)^(logTwo m*(3:ℝ))=((2:ℝ)^logTwo m)^3 := by
      simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2) (logTwo m) 3
    rw [cube,two_logTwo hm]
  simpa only [power] using factor

theorem six_long_slack {A m : ℝ} (hA : 3≤A) (hm : 1≤m) :
    6*((m+2)^3)⁻¹≤shortSlack A m/2 := by
  have lower := shortSlack_lower hA hm
  have polynomial : 24*m≤(m+2)^3 := by
    nlinarith [sq_nonneg (m-1),pow_nonneg (show 0≤m by linarith) 3]
  have inverse : 6/((m+2)^3)≤1/(4*m) := by
    apply (div_le_div_iff₀ (by positivity : 0<(m+2)^3) (by positivity : 0<4*m)).mpr
    nlinarith
  have halved : 1/(4*m)≤shortSlack A m/2 := by
    convert div_le_div_of_nonneg_right lower (by norm_num : (0:ℝ)≤2) using 1 <;> field_simp <;> ring
  simpa only [div_eq_mul_inv] using inverse.trans halved

theorem asymmetric_node_budget {A m short long : ℝ} (hA : 5≤A) (hm : 1≤m)
    (hshort : 1≤short) (hshortm : short≤m)
    (hlong : 3*logTwo m≤A*(psi m-psi (m-long))) :
    1+weight A (m-short)+6*weight A (m-long)≤weight A m := by
  have first := short_factor (by linarith : 0≤A) (by linarith : 0<m) hshort hshortm
  have second := cubic_long_factor (by linarith : 0≤m) hlong
  have slack := six_long_slack (by linarith : 3≤A) hm
  have weightNonneg := (weight_pos A m).le
  have longPaid := (mul_le_mul_of_nonneg_left second (by norm_num : (0:ℝ)≤6)).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right slack weightNonneg)
  have lower := shortSlack_lower (by linarith : 3≤A) hm
  have linear := psi_weight_pays_linear hA hm
  have direct : 1≤(shortSlack A m/2)*weight A m := by
    have low : 1/(4*m)≤shortSlack A m/2 := by
      convert div_le_div_of_nonneg_right lower (by norm_num : (0:ℝ)≤2) using 1 <;> field_simp <;> ring
    have paid := mul_le_mul_of_nonneg_right low weightNonneg
    have one : 1≤(1/(4*m))*weight A m := by
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ (by positivity : 0<4*m)).mpr (by simpa using linear)
    exact one.trans paid
  linarith

end
end SmallDiameterColoring.D3C65.Analysis
