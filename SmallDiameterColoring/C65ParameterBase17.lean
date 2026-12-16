import SmallDiameterColoring.C65Parameters17
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace SmallDiameterColoring.C65.Parameters17
open Filter

theorem ell_real_log_bound (m : Nat) :
    (ell m:ℝ)≤Real.log ((m:ℝ)+2)/Real.log 2+1 := by
  have bound := Real.natLog_le_logb (m+2) 2
  simpa only [ell,Nat.log2_eq_log_two,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    Real.logb] using add_le_add_right bound 1

theorem eventually_scaled_ell (K : Nat) : ∀ᶠm : Nat in atTop,K*ell m≤m := by
  let eps : ℝ := Real.log 2/(4*(K+1))
  have logpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  have epspos : 0<eps := by dsimp [eps]; positivity
  have castTendsto : Tendsto (fun m : Nat => (m:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have eventual := (Real.isLittleO_log_id_atTop.comp_tendsto castTendsto).bound epspos
  filter_upwards [eventual,eventually_ge_atTop (4*K+8)] with m hlog hlarge
  have mlarge : (4:ℝ)*K+8≤m := by exact_mod_cast hlarge
  have argpos : (0:ℝ)≤(m:ℝ)+2 := by positivity
  have lnpos : 0≤Real.log ((m:ℝ)+2) := Real.log_nonneg (by
    have nonneg : (0:ℝ)≤m := Nat.cast_nonneg m
    linarith)
  change ‖Real.log ((m:ℝ)+2)‖≤eps*‖(m:ℝ)+2‖ at hlog
  simp only [Real.norm_eq_abs,abs_of_nonneg argpos,abs_of_nonneg lnpos] at hlog
  have epsCancel : (4*((K:ℝ)+1))*eps=Real.log 2 := by
    dsimp [eps]
    field_simp
  have scaledLog := mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ)≤4*((K:ℝ)+1))
  rw [←mul_assoc,epsCancel] at scaledLog
  have ellScaled : Real.log 2*(ell m:ℝ)≤Real.log ((m:ℝ)+2)+Real.log 2 := by
    have scaled := mul_le_mul_of_nonneg_left (ell_real_log_bound m) logpos.le
    have rearrange : Real.log 2*(Real.log ((m:ℝ)+2)/Real.log 2+1)=
        Real.log ((m:ℝ)+2)+Real.log 2 := by field_simp
    rwa [rearrange] at scaled
  have both : Real.log 2*(4*((K:ℝ)+1)*(ell m:ℝ))≤Real.log 2*((m:ℝ)+4*K+6) := by
    calc
      _=(4*((K:ℝ)+1))*(Real.log 2*(ell m:ℝ)) := by ring
      _≤(4*((K:ℝ)+1))*(Real.log ((m:ℝ)+2)+Real.log 2) :=
        mul_le_mul_of_nonneg_left ellScaled (by positivity)
      _=(4*((K:ℝ)+1))*Real.log ((m:ℝ)+2)+(4*((K:ℝ)+1))*Real.log 2 := by ring
      _≤Real.log 2*((m:ℝ)+2)+(4*((K:ℝ)+1))*Real.log 2 :=
        add_le_add_right scaledLog _
      _=_ := by ring
  have bound := (mul_le_mul_left logpos).mp both
  have answer : (K:ℝ)*(ell m:ℝ)≤m := by
    have knonneg : (0:ℝ)≤K := Nat.cast_nonneg K
    have enonneg : (0:ℝ)≤ell m := Nat.cast_nonneg (ell m)
    nlinarith [mul_nonneg knonneg enonneg]
  exact_mod_cast answer

theorem q_square_upper {C m : Nat} (hm : 0<m) :
    q C m*q C m≤4*C*C*(m*ell m) := by
  have Npos : 1≤m*ell m := by have hL := ell_pos m; nlinarith
  have Spos : 1≤Nat.sqrt (m*ell m) := (Nat.le_sqrt).mpr (by simpa using Npos)
  have upper := Nat.sqrt_le (m*ell m)
  have step : Nat.sqrt (m*ell m)+1≤2*Nat.sqrt (m*ell m) := by omega
  have squared := Nat.mul_self_le_mul_self step
  have rhs := Nat.mul_le_mul_left 4 upper
  have all : (Nat.sqrt (m*ell m)+1)*(Nat.sqrt (m*ell m)+1)≤4*(m*ell m) := by nlinarith
  have scaled := Nat.mul_le_mul_left (C*C) all
  simpa only [q,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using scaled

theorem nonbase_of_ell_bound {C m : Nat} (hC : 0<C) (hm : 0<m)
    (large : 1600*C*C*ell m≤m) : q C m<m/10 := by
  have upper := q_square_upper (C := C) hm
  have scaled := Nat.mul_le_mul_left 400 upper
  have paid := Nat.mul_le_mul_left m large
  have square : (20*q C m)*(20*q C m)≤m*m := by nlinarith
  have linear : 20*q C m≤m := Nat.mul_self_le_mul_self_iff.mp square
  have halves : 2*q C m≤m/10 := (Nat.le_div_iff_mul_le (by decide : 0<10)).mpr (by nlinarith)
  have positive := q_pos hC m
  omega

theorem eventually_nonbase {C : Nat} (hC : 0<C) :
    ∀ᶠm : Nat in atTop,q C m<m/10 := by
  filter_upwards [eventually_scaled_ell (1600*C*C),eventually_ge_atTop 1] with m hlarge hm
  exact nonbase_of_ell_bound hC hm hlarge

theorem exists_absolute_base {C : Nat} (hC : 0<C) :
    ∃M : Nat,∀m : Nat,M≤m → q C m<m/10 :=
  eventually_atTop.mp (eventually_nonbase hC)

end SmallDiameterColoring.C65.Parameters17
