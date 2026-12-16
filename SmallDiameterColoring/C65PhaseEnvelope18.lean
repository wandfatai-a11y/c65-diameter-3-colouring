import SmallDiameterColoring.C65ParametersReal17
import SmallDiameterColoring.C65PhaseWords17
import SmallDiameterColoring.C65Asymmetric17

namespace SmallDiameterColoring.D3C65.Analysis18
open SmallDiameterColoring.C65.Parameters17
open SmallDiameterColoring.D3C65.Analysis
noncomputable section

def traceEnvelope18 (m q j : Nat) : Nat := 3^j*(m+2)^(6144*m/q+3)
def phaseExponent18 : ℝ := 14000
def globalExponent18 : ℝ := 1073741824

theorem ell_le_add_two18 (m : Nat) : ell m≤m+2 := by
  have h := Nat.log_lt_self 2 (show m+2≠0 by omega)
  simp only [ell,Nat.log2_eq_log_two]
  omega

theorem ell_power_cover18 (m : Nat) : m+2≤2^(ell m) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1<2) (m+2)
  simpa only [ell,Nat.log2_eq_log_two] using h.le

theorem logTwo_le_two_psi18 {m : Nat} (hm : 0<m) : logTwo (m:ℝ)≤2*psi m := by
  have lower := logTwo_pos (Nat.cast_nonneg m)
  have upper : logTwo (m:ℝ)≤3*(m:ℝ) := by
    have cast : (ell m:ℝ)≤(m:ℝ)+2 := by exact_mod_cast ell_le_add_two18 m
    have h := (logTwo_le_ell m).trans cast
    have one : (1:ℝ)≤m := by exact_mod_cast hm
    linarith
  have square := psi_square (Nat.cast_nonneg m)
  have paid := mul_le_mul_of_nonneg_right upper lower.le
  have pn := psi_nonneg (m:ℝ)
  nlinarith [sq_nonneg (logTwo (m:ℝ)-psi m)]

theorem trace_integer_exponent18 (m q j : Nat) :
    traceEnvelope18 m q j≤2^(2*j+ell m*(6144*m/q+3)) := by
  have first : 3^j≤(2^2)^j := Nat.pow_le_pow_left (by norm_num : 3≤2^2) j
  have second := Nat.pow_le_pow_left (ell_power_cover18 m) (6144*m/q+3)
  calc
    _≤(2^2)^j*(2^(ell m))^(6144*m/q+3) := Nat.mul_le_mul first second
    _=_ := by rw [←pow_mul,←pow_mul,←pow_add]

theorem trace_exponent_bound18 {m j : Nat} (hm : 0<m) (hj : 4*j≤q 32 m) :
    ((2*j+ell m*(6144*m/q 32 m+3):Nat):ℝ)≤phaseExponent18*psi m := by
  let Q : ℝ := q 32 m
  let f : ℝ := (6144*m/q 32 m:Nat)
  have qp := q_real_bounds (C:=32) hm
  have psip := psi_pos (by exact_mod_cast hm : (0:ℝ)<m)
  have qlower : psi (m:ℝ)≤Q := by dsimp [Q]; norm_num at qp; nlinarith [psi_nonneg (m:ℝ)]
  have qupper : Q≤128*psi (m:ℝ) := by dsimp [Q]; norm_num at qp; exact qp.2
  have fpos : 0≤f := by dsimp [f]; positivity
  have floorPaid : f*Q≤6144*(m:ℝ) := by
    dsimp [f,Q]
    exact_mod_cast Nat.div_mul_le_self (6144*m) (q 32 m)
  have fp : f*psi (m:ℝ)≤6144*(m:ℝ) :=
    (mul_le_mul_of_nonneg_left qlower fpos).trans floorPaid
  have el := ell_le_twice_logTwo m
  have logp := (logTwo_pos (Nat.cast_nonneg m)).le
  have small := mul_le_mul_of_nonneg_right el (mul_nonneg fpos psip.le)
  have paid := mul_le_mul_of_nonneg_left fp (show 0≤2*logTwo (m:ℝ) by positivity)
  have ef : (ell m:ℝ)*f≤12288*psi (m:ℝ) := by
    apply (mul_le_mul_right psip).mp
    calc
      _≤2*logTwo (m:ℝ)*(f*psi (m:ℝ)) := by nlinarith [small]
      _≤2*logTwo (m:ℝ)*(6144*m) := paid
      _=(12288*psi (m:ℝ))*psi (m:ℝ) := by
        have square := psi_square (Nat.cast_nonneg m)
        nlinarith [square]
  have ellPsi : (ell m:ℝ)≤4*psi (m:ℝ) := by linarith [logTwo_le_two_psi18 hm]
  have jpaid : (4:ℝ)*j≤Q := by dsimp [Q]; exact_mod_cast hj
  have jbound : (2:ℝ)*j≤64*psi (m:ℝ) := by linarith
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  change 2*(j:ℝ)+(ell m:ℝ)*(f+3)≤_
  unfold phaseExponent18
  nlinarith

theorem trace_envelope_subexponential18 {m j : Nat} (hm : 0<m) (hj : 4*j≤q 32 m) :
    (traceEnvelope18 m (q 32 m) j:ℝ)≤(2:ℝ)^(phaseExponent18*psi m) := by
  have cast : (traceEnvelope18 m (q 32 m) j:ℝ)≤
      (2:ℝ)^(2*j+ell m*(6144*m/q 32 m+3)) := by
    exact_mod_cast trace_integer_exponent18 m (q 32 m) j
  have bound := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (trace_exponent_bound18 hm hj)
  exact cast.trans (by simpa only [Real.rpow_natCast] using bound)

theorem phase_contraction_slack18 :
    phaseExponent18+1≤globalExponent18*(1-Real.sqrt (1-(1:ℝ)/8192)) := by
  have square := Real.sq_sqrt (show (0:ℝ)≤1-1/8192 by norm_num)
  have nonneg := Real.sqrt_nonneg (1-(1:ℝ)/8192)
  have upper : Real.sqrt (1-(1:ℝ)/8192)≤1 := by nlinarith
  have paid : (1:ℝ)/8192/2≤1-Real.sqrt (1-(1:ℝ)/8192) := by
    nlinarith [sq_nonneg (1-Real.sqrt (1-(1:ℝ)/8192))]
  unfold phaseExponent18 globalExponent18
  nlinarith

theorem macro_envelope_conservation18 {m j : Nat} (hm : 0<m) (hj : 4*j≤q 32 m) :
    (traceEnvelope18 m (q 32 m) j:ℝ)*weight globalExponent18 ((1-(1:ℝ)/8192)*m)≤
      weight globalExponent18 m := by
  have budget := macro_weight_budget (m:=(m:ℝ)) (A:=globalExponent18)
    (B:=phaseExponent18) (eta:=(1:ℝ)/8192) (Nat.cast_nonneg m)
    (by norm_num [globalExponent18]) (by norm_num) (by norm_num)
    (by linarith [phase_contraction_slack18])
  exact (mul_le_mul_of_nonneg_right (trace_envelope_subexponential18 hm hj)
    (weight_pos globalExponent18 _).le).trans budget

end
end SmallDiameterColoring.D3C65.Analysis18
