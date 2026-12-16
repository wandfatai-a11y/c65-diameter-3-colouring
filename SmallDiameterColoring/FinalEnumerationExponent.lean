import SmallDiameterColoring.FullFamilyEnumeration
import SmallDiameterColoring.AsymmetricRecurrence

namespace SmallDiameterColoring
namespace Sampling

theorem full_guesses_polynomial_prefactor {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (p : Nat) (hp0 : 0 < p) (hm : 0 < Exec.mu s) (hp : p ≤ 2*Exec.mu s) :
    (rawCandidates g s (fullFamily g s p hp0)).length ≤ 17*(Exec.mu s)^5*3^(K*D2.R (Exec.mu s)) := by
  have hb := fullFamily_all_guesses_count g s p hp0 hm
  have hpow := Nat.pow_le_pow_left hp 4
  have hm2 := Nat.pow_le_pow_right hm (by decide : 2 ≤ 5)
  have hp4 : (p*p)*(p*p) ≤ 16*(Exec.mu s)^4 := by nlinarith [hpow]
  have hmul := Nat.mul_le_mul_left (Exec.mu s) hp4
  have hfactor : (Exec.mu s)^2+Exec.mu s*((p*p)*(p*p)) ≤ 17*(Exec.mu s)^5 := by nlinarith
  exact Nat.le_trans hb (Nat.mul_le_mul_right _ hfactor)

theorem ceilRoot_real_bound (m : Nat) (hm : 0 < m) :
    (D2.R m : ℝ) ≤ 2*Recurrence.cubeRoot m := by
  have hc := cubeCeil_upper m hm
  have hc' : (D2.R m : ℝ)^3 ≤ 8*(m : ℝ) := by exact_mod_cast hc
  have hq := Recurrence.cubeRoot_cube m (by positivity)
  have hq0 := Recurrence.cubeRoot_nonneg m (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ (D2.R m : ℝ))
    (mul_nonneg (by norm_num) hq0) (by decide : 3 ≠ 0)).mp
  nlinarith

theorem real_power_two_cuberoot (m : Nat) (hm : 0 < m) :
    Recurrence.cubeRoot m ≤ (2 : ℝ)^(Recurrence.cubeRoot m) := by
  have hq := Recurrence.cubeRoot_one_le m (by exact_mod_cast hm)
  have hb := one_add_mul_self_le_rpow_one_add (s := (1 : ℝ)) (by norm_num) hq
  norm_num at hb
  linarith

theorem final_all_guesses_exponential {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (p : Nat) (hp0 : 0 < p) (hm : 0 < Exec.mu s) (hp : p ≤ 2*Exec.mu s) :
    ((rawCandidates g s (fullFamily g s p hp0)).length : ℝ) ≤
      (2 : ℝ)^(((4*K+20 : Nat) : ℝ)*Recurrence.cubeRoot (Exec.mu s)) := by
  let q := Recurrence.cubeRoot (Exec.mu s)
  have hq : 1 ≤ q := Recurrence.cubeRoot_one_le _ (by exact_mod_cast hm)
  have hq0 : 0 ≤ q := by linarith
  have hq3 : q^3 = (Exec.mu s : ℝ) := Recurrence.cubeRoot_cube _ (by positivity)
  have hb := real_power_two_cuberoot (Exec.mu s) hm
  have hpref : 17*(Exec.mu s : ℝ)^5 ≤ (2 : ℝ)^((20 : ℝ)*q) := by
    have hmon := pow_le_pow_left₀ hq0 hb 15
    have hpow : (Exec.mu s : ℝ)^5 = q^15 := by rw [← hq3]; ring
    have he : ((2 : ℝ)^q)^15 = (2 : ℝ)^((15 : ℝ)*q) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1 <;> norm_num <;> ring
    rw [← hpow,he] at hmon
    have h17 : (17 : ℝ) ≤ (2 : ℝ)^((5 : ℝ)*q) := by
      have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (5 : ℝ) ≤ 5*q by linarith)
      norm_num at hh
      linarith
    have hx := mul_le_mul h17 hmon (by positivity : (0 : ℝ) ≤ (Exec.mu s : ℝ)^5)
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (5*q)))
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hx
    convert hx using 1 <;> congr 1 <;> ring
  have hcolors : ((3 : Nat)^(K*D2.R (Exec.mu s)) : ℝ) ≤ (2 : ℝ)^(((4*K : Nat) : ℝ)*q) := by
    norm_num only [Nat.cast_ofNat]
    rw [← Real.rpow_natCast]
    have hb := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)
      (show (0 : ℝ) ≤ ((K*D2.R (Exec.mu s) : Nat) : ℝ) by positivity)
    have he : (4 : ℝ)^((K*D2.R (Exec.mu s) : Nat) : ℝ) =
        (2 : ℝ)^(2*((K*D2.R (Exec.mu s) : Nat) : ℝ)) := by
      rw [show (4 : ℝ) = (2 : ℝ)^((2 : Nat)) by norm_num,
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [he] at hb
    apply hb.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hr := ceilRoot_real_bound (Exec.mu s) hm
    push_cast
    dsimp only [q] at *
    nlinarith
  have hraw := full_guesses_polynomial_prefactor g s p hp0 hm hp
  have hraw' : ((rawCandidates g s (fullFamily g s p hp0)).length : ℝ) ≤
      17*(Exec.mu s : ℝ)^5*((3 : Nat)^(K*D2.R (Exec.mu s)) : ℝ) := by exact_mod_cast hraw
  have htotal := mul_le_mul hpref hcolors (by positivity)
    (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (20*q)))
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at htotal
  apply hraw'.trans
  convert htotal using 1 <;> push_cast <;> congr 1 <;> ring

end Sampling
end SmallDiameterColoring
