import SmallDiameterColoring.C65Asymmetric17
import SmallDiameterColoring.C65ParametersReal17

namespace SmallDiameterColoring.C65.BranchBudgets17
open SmallDiameterColoring.D3C65.Analysis
open SmallDiameterColoring.C65.Parameters17
open scoped BigOperators
noncomputable section

theorem long_threshold_gain {C m : Nat} {A t : ℝ} (hC : 0<C) (hm : 0<m)
    (hA : 72*(C:ℝ)≤A) (ht : (longThreshold C m:ℝ)/3≤t) (htm : t≤m) :
    3*logTwo (m:ℝ)≤A*(psi (m:ℝ)-psi ((m:ℝ)-t)) := by
  have mpos : (0:ℝ)<m := by exact_mod_cast hm
  have cpos : (0:ℝ)<C := by exact_mod_cast hC
  have tnonneg : 0≤t := (by positivity : (0:ℝ)≤(longThreshold C m:ℝ)/3).trans ht
  have finite := psi_finite_drop mpos tnonneg htm
  have finitePaid : psi (m:ℝ)*t≤2*m*(psi (m:ℝ)-psi ((m:ℝ)-t)) := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : (0:ℝ)<2*m)).mp finite
  have tScaled : (longThreshold C m:ℝ)≤3*t := by
    simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mp ht
  have scale := (div_le_div_iff₀ (by positivity : (0:ℝ)<4*C) mpos).mp
    (long_potential_scale hC hm)
  have mass : (m:ℝ)*logTwo (m:ℝ)≤
      (m:ℝ)*(24*C*(psi (m:ℝ)-psi ((m:ℝ)-t))) := by
    calc
      _≤4*C*((longThreshold C m:ℝ)*psi (m:ℝ)) := by nlinarith [scale]
      _≤4*C*((3*t)*psi (m:ℝ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right tScaled (psi_nonneg _)) (by positivity)
      _=12*C*(psi (m:ℝ)*t) := by ring
      _≤12*C*(2*m*(psi (m:ℝ)-psi ((m:ℝ)-t))) :=
        mul_le_mul_of_nonneg_left finitePaid (by positivity)
      _=_ := by ring
  have reduced := (mul_le_mul_left mpos).mp mass
  have gapNonneg : 0≤psi (m:ℝ)-psi ((m:ℝ)-t) := by
    have positive : 0≤psi (m:ℝ)*t/(2*m) :=
      div_nonneg (mul_nonneg (psi_nonneg _) tnonneg) (by positivity)
    linarith
  have pay := mul_le_mul_of_nonneg_right hA gapNonneg
  nlinarith

theorem long_threshold_factor {C m : Nat} {A t : ℝ} (hC : 0<C) (hm : 0<m)
    (hA : 72*(C:ℝ)≤A) (ht : (longThreshold C m:ℝ)/3≤t) (htm : t≤m) :
    weight A ((m:ℝ)-t)≤(((m:ℝ)+2)^3)⁻¹*weight A m :=
  cubic_long_factor (Nat.cast_nonneg m) (long_threshold_gain hC hm hA ht htm)

theorem threshold_asymmetric_budget {C m : Nat} {A short long : ℝ}
    (hC : 0<C) (hm : 0<m) (hA : 72*(C:ℝ)≤A)
    (hshort : 1≤short) (hshortm : short≤m)
    (hlong : (longThreshold C m:ℝ)/3≤long) (hlongm : long≤m) :
    1+weight A ((m:ℝ)-short)+6*weight A ((m:ℝ)-long)≤weight A m := by
  have cone : (1:ℝ)≤C := by exact_mod_cast hC
  have mone : (1:ℝ)≤m := by exact_mod_cast hm
  apply asymmetric_node_budget (by nlinarith : (5:ℝ)≤A) mone hshort hshortm
  exact long_threshold_gain hC hm hA hlong hlongm

theorem delta_threshold_gain {C m : Nat} {t : ℝ} (hC : 0<C) (hm : 0<m)
    (ht : (delta C m:ℝ)≤t) (htm : t≤m) :
    (1:ℝ)/(8*C)≤psi (m:ℝ)-psi ((m:ℝ)-t) := by
  have mpos : (0:ℝ)<m := by exact_mod_cast hm
  have cpos : (0:ℝ)<C := by exact_mod_cast hC
  have tnonneg : 0≤t := (Nat.cast_nonneg (delta C m)).trans ht
  have finite := psi_finite_drop mpos tnonneg htm
  have finitePaid : psi (m:ℝ)*t≤2*m*(psi (m:ℝ)-psi ((m:ℝ)-t)) := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : (0:ℝ)<2*m)).mp finite
  have scale := (div_le_div_iff₀ (by positivity : (0:ℝ)<4*C) mpos).mp
    (delta_potential_scale hC hm)
  have mass : (m:ℝ)≤(m:ℝ)*(8*C*(psi (m:ℝ)-psi ((m:ℝ)-t))) := by
    calc
      _≤4*C*((delta C m:ℝ)*psi (m:ℝ)) := by nlinarith [scale]
      _≤4*C*(t*psi (m:ℝ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht (psi_nonneg _)) (by positivity)
      _=4*C*(psi (m:ℝ)*t) := by ring
      _≤4*C*(2*m*(psi (m:ℝ)-psi ((m:ℝ)-t))) :=
        mul_le_mul_of_nonneg_left finitePaid (by positivity)
      _=_ := by ring
  have reduced : 1≤8*C*(psi (m:ℝ)-psi ((m:ℝ)-t)) := by nlinarith [mass]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<8*C)).mpr
  nlinarith

theorem delta_exponent_gain {C m : Nat} {A t : ℝ} (hC : 0<C) (hm : 0<m)
    (hA : 64*(C:ℝ)≤A) (ht : (delta C m:ℝ)≤t) (htm : t≤m) :
    3≤A*(psi (m:ℝ)-psi ((m:ℝ)-t)) := by
  have cpos : (0:ℝ)<C := by exact_mod_cast hC
  have gap := delta_threshold_gain hC hm ht htm
  have scaled := (div_le_iff₀ (by positivity : (0:ℝ)<8*C)).mp gap
  have gapNonneg : 0≤psi (m:ℝ)-psi ((m:ℝ)-t) := by
    have pos : (0:ℝ)<1/(8*C) := by positivity
    linarith
  have paid := mul_le_mul_of_nonneg_right hA gapNonneg
  nlinarith

theorem constant_three_factor {A m t : ℝ}
    (gain : 3≤A*(psi m-psi (m-t))) : weight A (m-t)≤(1/8)*weight A m := by
  have factor : weight A (m-t)≤(2:ℝ)^(-(3:ℝ))*weight A m := by
    unfold weight
    rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    nlinarith
  have power : (2:ℝ)^(-(3:ℝ))=(1:ℝ)/8 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    norm_num
  simpa only [power] using factor

theorem delta_threshold_factor {C m : Nat} {A t : ℝ} (hC : 0<C) (hm : 0<m)
    (hA : 64*(C:ℝ)≤A) (ht : (delta C m:ℝ)≤t) (htm : t≤m) :
    weight A ((m:ℝ)-t)≤(1/8)*weight A m :=
  constant_three_factor (delta_exponent_gain hC hm hA ht htm)

theorem all_long_family_budget {I : Type} (children : Finset I) (loss : I → ℝ)
    {C m : Nat} {A : ℝ} (hC : 0<C) (hm : 0<m) (hA : 64*(C:ℝ)≤A)
    (count : children.card≤6)
    (bounds : ∀i∈children,(delta C m:ℝ)≤loss i ∧ loss i≤m) :
    1+(∑i∈children,weight A ((m:ℝ)-loss i))≤weight A m := by
  have point : ∀i∈children,weight A ((m:ℝ)-loss i)≤(1/8)*weight A m := by
    intro i hi
    exact delta_threshold_factor hC hm hA (bounds i hi).1 (bounds i hi).2
  have sum := Finset.sum_le_sum point
  have cardinal : (children.card:ℝ)≤6 := by exact_mod_cast count
  have factor := mul_le_mul_of_nonneg_right cardinal
    (mul_nonneg (by norm_num : (0:ℝ)≤1/8) (weight_pos A m).le)
  have paid : (∑i∈children,weight A ((m:ℝ)-loss i))≤6*((1/8)*weight A m) := by
    apply sum.trans
    simpa only [Finset.sum_const,nsmul_eq_mul] using factor
  have cone : (1:ℝ)≤C := by exact_mod_cast hC
  have mone : (1:ℝ)≤m := by exact_mod_cast hm
  have parent := psi_weight_pays_linear (by nlinarith : (5:ℝ)≤A) mone
  nlinarith

end
end SmallDiameterColoring.C65.BranchBudgets17
