import SmallDiameterColoring.RealRecurrence
import Mathlib.Data.Nat.Log

open Filter Asymptotics

namespace SmallDiameterColoring
namespace Recurrence

noncomputable section

theorem ell_log_bound (n : Nat) (hn : 2 ≤ n) :
    (D2.ell n : ℝ) ≤ (3/Real.log 2)*Real.log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hp := Nat.log2_self_le (show n+1 ≠ 0 by omega)
  have hc : (2 : ℝ)^(Nat.log2 (n+1)) ≤ (n : ℝ)+1 := by exact_mod_cast hp
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2^(Nat.log2 (n+1))) hc
  rw [Real.log_pow] at hlog
  have hb : (n : ℝ)+1 ≤ 2*(n : ℝ) := by exact_mod_cast (show n+1 ≤ 2*n by omega)
  have hlog2 := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ)+1) hb
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hn0)] at hlog2
  have hbase : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have he : (D2.ell n : ℝ) = (Nat.log2 (n+1) : ℝ)+1 := by simp [D2.ell]
  rw [he]
  calc
    _ ≤ (3*Real.log n)/Real.log 2 := (le_div_iff₀ hl2).mpr (by nlinarith)
    _ = _ := by ring

theorem ell_power_littleO :
    (fun n : Nat => (D2.ell n : ℝ)^20) =o[atTop] (fun n : Nat => cubeRoot n) := by
  have hreal : (fun x : ℝ => (Real.log x)^20) =o[atTop] (fun x : ℝ => cubeRoot x) := by
    simpa only [cubeRoot,Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((20 : Nat) : ℝ) (s := 1/3) (by norm_num))
  have hnat : (fun n : Nat => (Real.log (n : ℝ))^20) =o[atTop] (fun n : Nat => cubeRoot n) :=
    hreal.comp_tendsto tendsto_natCast_atTop_atTop
  have hbound : (fun n : Nat => (D2.ell n : ℝ)^20) =O[atTop]
      (fun n : Nat => (Real.log (n : ℝ))^20) := by
    apply IsBigO.of_bound ((3/Real.log 2)^20)
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (D2.ell n : ℝ)) (ell_log_bound n hn) 20
    simpa only [mul_pow] using hp
  exact hbound.trans_isLittleO hnat

theorem smallCutoff_eventually_le_cubeRoot (M0 : Nat) :
    ∀ᶠ n : Nat in atTop, (D2.smallCutoff n M0 : ℝ) ≤ cubeRoot n := by
  have hroot : Tendsto (fun n : Nat => cubeRoot n) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ell_power_littleO.bound (c := 1) (by norm_num),
    hroot.eventually (eventually_ge_atTop (M0 : ℝ))] with n hell hM
  have he : (D2.ell n : ℝ)^20 ≤ cubeRoot n := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0 : ℝ) ≤ (D2.ell n : ℝ)^20),
      abs_of_nonneg (cubeRoot_nonneg n (by positivity)),one_mul] using hell
  simpa [D2.smallCutoff,Nat.cast_max,Nat.cast_pow] using max_le hM he

theorem smallCutoff_mono (M0 n N : Nat) (hn : n ≤ N) :
    D2.smallCutoff n M0 ≤ D2.smallCutoff N M0 := by
  have he : D2.ell n ≤ D2.ell N := by
    unfold D2.ell
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hn 1)) 1
  exact max_le_max_left M0 (Nat.pow_le_pow_left he 20)

theorem small_cases_absorbed (M0 : Nat) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : Nat,
      (3 : ℝ)^(D2.smallCutoff n M0)*weight C n ≤ B*weight (C+2) n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (smallCutoff_eventually_le_cubeRoot M0)
  let B : ℝ := (3 : ℝ)^(D2.smallCutoff N M0)
  have hB : 0 < B := pow_pos (by norm_num) _
  refine ⟨B,hB,?_⟩
  intro n
  have hq := cubeRoot_nonneg n (by positivity)
  have hw : 0 < weight C n := Real.rpow_pos_of_pos (by norm_num) _
  have hsum : weight C n*weight 2 n = weight (C+2) n := by
    unfold weight
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
  by_cases hn : N ≤ n
  · have hm := hN n hn
    have h3 : (3 : ℝ)^(D2.smallCutoff n M0) ≤ (3 : ℝ)^(cubeRoot n) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hm
    have h4 : (3 : ℝ)^(cubeRoot n) ≤ weight 2 n := by
      have hh := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) hq
      have he : (4 : ℝ)^(cubeRoot n) = weight 2 n := by
        unfold weight
        rw [show (4 : ℝ) = (2 : ℝ)^((2 : Nat)) by norm_num,
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact hh.trans_eq he
    have hh := mul_le_mul_of_nonneg_right (h3.trans h4) (le_of_lt hw)
    rw [mul_comm (weight 2 n),hsum] at hh
    exact hh.trans (le_mul_of_one_le_left (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hB1)
  · have hm := smallCutoff_mono M0 n N (by omega)
    have hh : (3 : ℝ)^(D2.smallCutoff n M0) ≤ B := pow_le_pow_right₀ (by norm_num) hm
    have hweight : weight C n ≤ weight (C+2) n := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith
    exact mul_le_mul hh hweight (le_of_lt hw) (le_of_lt hB)

end
end Recurrence
end SmallDiameterColoring


