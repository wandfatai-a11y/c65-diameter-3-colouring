import SmallDiameterColoring.AsymmetricRecurrence
import SmallDiameterColoring.SmallCaseAbsorption

namespace SmallDiameterColoring
namespace Recurrence

noncomputable section

def chosenC (b : ℝ) : ℝ := max 27 (96*(b+1))

theorem b1_contraction (C : ℝ) (hC : 12 ≤ C) : 3*(2 : ℝ)^(-C/3) ≤ 1/2 := by
  have hh : (2 : ℝ)^(-C/3) ≤ (2 : ℝ)^(-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  norm_num at hh
  linarith

theorem sum_length_bound (xs : List ℝ) (f : ℝ → ℝ) (bound : ℝ)
    (h : ∀ x ∈ xs, f x ≤ bound) : (xs.map f).sum ≤ xs.length*bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := ih (by intro y hy; exact h y (by simp [hy]))
    have hx := h x (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

theorem b1_node_budget (C measure : ℝ) (hC : 12 ≤ C) (hm : 1 ≤ measure)
    (children : List ℝ) (hcount : children.length ≤ 3)
    (hchildren : ∀ child ∈ children, 0 ≤ child ∧ child ≤ measure ∧ measure^2 ≤ (measure-child)^3) :
    1+(children.map (weight C)).sum ≤ weight C measure := by
  have hw : 0 < weight C measure := Real.rpow_pos_of_pos (by norm_num) _
  have hsum := sum_length_bound children (weight C) ((2 : ℝ)^(-C/3)*weight C measure) (by
    intro child hc
    have hh := hchildren child hc
    have hfactor := b1_weight_factor C measure (measure-child) (by linarith) (by linarith) (by linarith) (by linarith) hh.2.2
    simpa only [sub_sub_cancel] using hfactor)
  have hn : (children.length : ℝ) ≤ 3 := by exact_mod_cast hcount
  have hratio := mul_le_mul_of_nonneg_right (b1_contraction C hC) (le_of_lt hw)
  have hlength := mul_le_mul_of_nonneg_right hn (le_of_lt (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-C/3)) hw))
  have hweight := weight_pays_linear C measure (by linarith) hm
  nlinarith

theorem b2_node_budget (C measure ell short long : ℝ) (hC : 27 ≤ C) (hm : 1 ≤ measure)
    (hell : 1 ≤ ell) (hscale : measure ≤ (2 : ℝ)^ell)
    (hs : 0 ≤ short) (hshort : 1 ≤ measure-short)
    (hl : 0 ≤ long) (hlong : long ≤ measure)
    (hdegree : ell^3*measure^2 ≤ 27*(measure-long)^3) :
    1+weight C short+weight C long ≤ weight C measure := by
  have hw : 0 < weight C measure := Real.rpow_pos_of_pos (by norm_num) _
  have hshortw := short_weight_factor C measure (measure-short) (by linarith) (by linarith) hshort (by linarith)
  have hlongw := long_weight_factor C measure (measure-long) ell (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hdegree
  simp only [sub_sub_cancel] at hshortw hlongw
  have hslack := long_slack C measure ell hC hm hell hscale
  have hpay := b2_direct_slack C measure (by linarith) hm
  have hlongbound := mul_le_mul_of_nonneg_right hslack (le_of_lt hw)
  nlinarith

theorem final_node_budget (b C measure : ℝ) (hb : 0 ≤ b) (hC : 96*(b+1) ≤ C)
    (hm : 1 ≤ measure) (children : List ℝ)
    (hcount : (children.length : ℝ) ≤ (2 : ℝ)^(b*cubeRoot measure))
    (hchildren : ∀ child ∈ children, 0 ≤ child ∧ child ≤ measure ∧ measure ≤ 32*(measure-child)) :
    (2 : ℝ)^(b*cubeRoot measure)+(children.map (weight C)).sum ≤ weight C measure := by
  have hC0 : 0 ≤ C := by linarith
  have hq := cubeRoot_one_le measure hm
  have hw : 0 < weight C measure := Real.rpow_pos_of_pos (by norm_num) _
  let factor : ℝ := (2 : ℝ)^(-C*cubeRoot measure/96)
  have hsum := sum_length_bound children (weight C) (factor*weight C measure) (by
    intro child hc
    have hh := hchildren child hc
    have hd := final_weight_factor C measure (measure-child) hC0 (by linarith) (by linarith) hh.2.2
    simpa only [sub_sub_cancel] using hd)
  have hn := mul_le_mul_of_nonneg_right hcount (le_of_lt (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-C*cubeRoot measure/96)) hw))
  have hhalf : (2 : ℝ)^(b*cubeRoot measure)*factor ≤ 1/2 := by
    dsimp only [factor]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hmono : (2 : ℝ)^(b*cubeRoot measure+-C*cubeRoot measure/96) ≤ (2 : ℝ)^(-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    norm_num at hmono
    simpa only [neg_mul] using hmono
  have hsumhalf := mul_le_mul_of_nonneg_right hhalf (le_of_lt hw)
  have hpay : (2 : ℝ)^(b*cubeRoot measure) ≤ weight C measure/2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have he : (2 : ℝ)^(b*cubeRoot measure)*2 = (2 : ℝ)^(b*cubeRoot measure+1) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [he]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have he : (2 : ℝ)^(b*cubeRoot measure)*(factor*weight C measure) =
      ((2 : ℝ)^(b*cubeRoot measure)*factor)*weight C measure := by ring
  rw [he] at hn
  linarith

theorem absolute_C_exists (b : ℝ) (_hb : 0 ≤ b) :
    ∃ C : ℝ, 12 ≤ C ∧ 27 ≤ C ∧ 96*(b+1) ≤ C := by
  refine ⟨chosenC b,?_,le_max_left _ _,le_max_right _ _⟩
  have hh := le_max_left (27 : ℝ) (96*(b+1))
  unfold chosenC
  linarith

-- A reusable charging theorem: a polynomial P is factored once, outside
-- the entire recurrence, and is never multiplied once per depth level.
theorem single_polynomial_factor (T W direct : Nat → ℝ) (children : Nat → List Nat)
    (P : ℝ) (hP : 0 ≤ P)
    (hdecrease : ∀ m, ∀ child ∈ children m, child < m)
    (hrec : ∀ m, T m ≤ P*direct m+((children m).map T).sum)
    (hcharge : ∀ m, direct m+((children m).map W).sum ≤ W m) :
    ∀ m, T m ≤ P*W m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hsum : ((children m).map T).sum ≤ ((children m).map (fun c => P*W c)).sum := by
      apply List.sum_le_sum
      intro x hx
      exact ih x (hdecrease m x hx)
    have hmul : ((children m).map (fun c => P*W c)).sum = P*((children m).map W).sum := by
      induction children m with
      | nil => simp
      | cons c cs iht => simp [iht,mul_add]
    calc
      T m ≤ P*direct m+((children m).map T).sum := hrec m
      _ ≤ P*direct m+((children m).map (fun c => P*W c)).sum := add_le_add_left hsum _
      _ = P*(direct m+((children m).map W).sum) := by rw [hmul]; ring
      _ ≤ P*W m := mul_le_mul_of_nonneg_left (hcharge m) hP

end
end Recurrence
end SmallDiameterColoring

