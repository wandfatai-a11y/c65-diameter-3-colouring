import SmallDiameterColoring.C65ParameterBase17
import SmallDiameterColoring.C65Potential17

namespace SmallDiameterColoring.C65.Parameters17
open SmallDiameterColoring.D3C65

theorem logTwo_le_ell (m : Nat) : Analysis.logTwo (m:ℝ)≤(ell m:ℝ) := by
  have bound := Nat.lt_floor_add_one (Real.logb (2:ℝ) (m+2:Nat))
  have floorEq := Real.natFloor_logb_natCast 2 (m+2)
  norm_num only [Nat.cast_ofNat] at floorEq
  rw [floorEq] at bound
  simpa only [ell,Nat.log2_eq_log_two,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    Real.logb,Analysis.logTwo] using bound.le

theorem logTwo_one_le (m : Nat) : (1:ℝ)≤Analysis.logTwo (m:ℝ) := by
  have bound := Analysis.logTwo_mono (a := 0) (b := (m:ℝ)) (by norm_num) (Nat.cast_nonneg m)
  simpa [Analysis.logTwo,ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))] using bound

theorem ell_le_twice_logTwo (m : Nat) : (ell m:ℝ)≤2*Analysis.logTwo (m:ℝ) := by
  have upper := ell_real_log_bound m
  have lower := logTwo_one_le m
  change (ell m:ℝ)≤Analysis.logTwo (m:ℝ)+1 at upper
  linarith

theorem q_real_bounds {C m : Nat} (hm : 0<m) :
    (C:ℝ)*Analysis.psi (m:ℝ)≤(q C m:ℝ) ∧
      (q C m:ℝ)≤4*C*Analysis.psi (m:ℝ) := by
  let Y : ℝ := (C:ℝ)*Analysis.psi (m:ℝ)
  have yNonneg : 0≤Y := mul_nonneg (Nat.cast_nonneg C) (Analysis.psi_nonneg _)
  have psiSquare : Analysis.psi (m:ℝ)*Analysis.psi (m:ℝ)=
      (m:ℝ)*Analysis.logTwo (m:ℝ) := by
    simpa only [pow_two] using Analysis.psi_square (Nat.cast_nonneg m)
  have ySquare : Y*Y=(C:ℝ)*C*((m:ℝ)*Analysis.logTwo (m:ℝ)) := by
    dsimp only [Y]
    calc
      _=(C:ℝ)*C*(Analysis.psi (m:ℝ)*Analysis.psi (m:ℝ)) := by ring
      _=_ := by rw [psiSquare]
  have lower : (C:ℝ)*C*((m:ℝ)*(ell m:ℝ))≤(q C m:ℝ)*(q C m:ℝ) := by
    exact_mod_cast q_square_lower C m
  have upper : (q C m:ℝ)*(q C m:ℝ)≤4*C*C*((m:ℝ)*(ell m:ℝ)) := by
    exact_mod_cast q_square_upper (C := C) hm
  have lowLog := mul_le_mul_of_nonneg_left (logTwo_le_ell m)
    (by positivity : (0:ℝ)≤(C:ℝ)*C*m)
  have upLog := mul_le_mul_of_nonneg_left (ell_le_twice_logTwo m)
    (by positivity : (0:ℝ)≤4*(C:ℝ)*C*m)
  have lowSquare : Y*Y≤(q C m:ℝ)*(q C m:ℝ) := by
    rw [ySquare]
    exact (by nlinarith : (C:ℝ)*C*((m:ℝ)*Analysis.logTwo (m:ℝ))≤
      (C:ℝ)*C*((m:ℝ)*(ell m:ℝ))).trans lower
  have upSquare : (q C m:ℝ)*(q C m:ℝ)≤(4*Y)*(4*Y) := by
    calc
      _≤4*C*C*((m:ℝ)*(ell m:ℝ)) := upper
      _≤8*(Y*Y) := by rw [ySquare]; nlinarith
      _≤_ := by nlinarith [sq_nonneg Y]
  have first := (mul_self_le_mul_self_iff yNonneg (Nat.cast_nonneg (q C m))).mpr lowSquare
  have lastNonneg : (0:ℝ)≤4*Y := mul_nonneg (by norm_num) yNonneg
  have last := (mul_self_le_mul_self_iff (Nat.cast_nonneg (q C m)) lastNonneg).mpr upSquare
  exact ⟨first,by simpa only [Y,mul_assoc] using last⟩

theorem delta_potential_scale {C m : Nat} (hC : 0<C) (hm : 0<m) :
    (1:ℝ)/(4*C)≤(delta C m:ℝ)*Analysis.psi (m:ℝ)/m := by
  have coverNat : m≤q C m*delta C m := ceil_cover m (q C m) (q_pos hC m)
  have cover : (m:ℝ)≤(q C m:ℝ)*(delta C m:ℝ) := by exact_mod_cast coverNat
  have upper := mul_le_mul_of_nonneg_right (q_real_bounds (C := C) hm).2 (Nat.cast_nonneg (delta C m))
  have pay := cover.trans upper
  have cpos : (0:ℝ)<C := by exact_mod_cast hC
  have mpos : (0:ℝ)<m := by exact_mod_cast hm
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<4*C) mpos).mpr
  nlinarith

theorem long_potential_scale {C m : Nat} (hC : 0<C) (hm : 0<m) :
    Analysis.logTwo (m:ℝ)/(4*C)≤(longThreshold C m:ℝ)*Analysis.psi (m:ℝ)/m := by
  have coverNat : m*ell m≤q C m*longThreshold C m := ceil_cover (m*ell m) (q C m) (q_pos hC m)
  have cover : (m:ℝ)*(ell m:ℝ)≤(q C m:ℝ)*(longThreshold C m:ℝ) := by exact_mod_cast coverNat
  have upper := mul_le_mul_of_nonneg_right (q_real_bounds (C := C) hm).2 (Nat.cast_nonneg (longThreshold C m))
  have lower := mul_le_mul_of_nonneg_left (logTwo_le_ell m) (Nat.cast_nonneg m)
  have pay := lower.trans (cover.trans upper)
  have cpos : (0:ℝ)<C := by exact_mod_cast hC
  have mpos : (0:ℝ)<m := by exact_mod_cast hm
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<4*C) mpos).mpr
  nlinarith

end SmallDiameterColoring.C65.Parameters17
