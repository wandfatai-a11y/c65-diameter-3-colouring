import SmallDiameterColoring.SamplingParameters

namespace SmallDiameterColoring
namespace Sampling

theorem sum_scale {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    Exec.sumOn xs (fun x => c*f x) = c*Exec.sumOn xs f := by
  induction xs with
  | nil => simp [Exec.sumOn]
  | cons x xs ih =>
    simp only [Exec.sumOn,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

theorem sum_congr {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x = g x) :
    Exec.sumOn xs f = Exec.sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [Exec.sumOn,List.map_cons,List.sum_cons] at ht ⊢
    rw [hx,ht]

def covered {Ω I : Type} (anchors : List I) (weight : I → Nat) (selected : Ω → I → Bool) (ω : Ω) : Nat :=
  Exec.sumOn anchors (fun i => weight i*(if selected ω i then 1 else 0))

theorem covered_sum {Ω I : Type} (outcomes : List Ω) (anchors : List I)
    (weight : I → Nat) (selected : Ω → I → Bool) :
    Exec.sumOn outcomes (covered anchors weight selected) =
      Exec.sumOn anchors (fun i => weight i*outcomes.countP (fun ω => selected ω i)) := by
  unfold covered
  rw [Exec.sumOn_swap]
  apply sum_congr
  intro i hi
  rw [sum_scale,Exec.sumOn_indicator]

-- h = m*W/N in numerator/denominator form. No pairwise independence is needed
-- for this first-moment identity.
theorem covered_mean_numerator {Ω I : Type} (outcomes : List Ω) (anchors : List I)
    (weight : I → Nat) (selected : Ω → I → Bool) (m : Nat)
    (hm : ∀ i ∈ anchors, outcomes.countP (fun ω => selected ω i) = m) :
    Exec.sumOn outcomes (covered anchors weight selected) = m*Exec.sumOn anchors weight := by
  rw [covered_sum]
  have hh : Exec.sumOn anchors (fun i => weight i*outcomes.countP (fun ω => selected ω i)) =
      Exec.sumOn anchors (fun i => m*weight i) := sum_congr _ _ _ (by
        intro i hi; rw [hm i hi,Nat.mul_comm])
  exact hh.trans (sum_scale _ _ _)

theorem diagonal_weight_bound {I : Type} (anchors : List I) (weight : I → Nat) (D : Nat)
    (hw : ∀ i ∈ anchors, weight i ≤ D) :
    Exec.sumOn anchors (fun i => weight i*weight i) ≤ D*Exec.sumOn anchors weight := by
  induction anchors with
  | nil => simp [Exec.sumOn]
  | cons i is ih =>
    have hi := Nat.mul_le_mul_right (weight i) (hw i (by simp))
    have ht := ih (by intro j hj; exact hw j (by simp [hj]))
    simp only [Exec.sumOn,List.map_cons,List.sum_cons,Nat.mul_add] at ht ⊢
    omega

theorem weighted_mean_lower (m W measure : Nat) (hW : measure ≤ 12*W) :
    m*measure ≤ 12*(m*W) := by
  have h := Nat.mul_le_mul_left m hW
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem weighted_markov {α : Type} (xs : List α) (value : α → Nat) (threshold : Nat) :
    threshold*xs.countP (fun x => decide (threshold ≤ value x)) ≤ Exec.sumOn xs value := by
  induction xs with
  | nil => simp [Exec.sumOn]
  | cons x xs ih =>
    simp only [List.countP_cons,Exec.sumOn,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    by_cases h : threshold ≤ value x <;>
      simp only [h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,
        Nat.mul_one,Nat.mul_zero,Nat.add_zero] <;> omega

def deviation (N S x : Nat) : Nat := if N*x ≤ S then S-N*x else N*x-S

theorem lower_tail_square (N S x : Nat) (h : 2*(N*x) < S) : S*S ≤ 4*(deviation N S x)^2 := by
  have hs : N*x ≤ S := by omega
  have hl : S ≤ 2*deviation N S x := by simp only [deviation,hs,ite_true]; omega
  have hh := Nat.pow_le_pow_left hl 2
  rw [Nat.mul_pow] at hh
  change S^2 ≤ 4*(deviation N S x)^2 at hh
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using hh

-- Chebyshev's lower-tail bound in exact integer form, using the actual sum of
-- squared deviations, not an assumed tail probability.
theorem chebyshev_lower {α : Type} (xs : List α) (X : α → Nat) (N S : Nat) :
    S*S*xs.countP (fun ω => decide (2*(N*X ω) < S)) ≤
      4*Exec.sumOn xs (fun ω => (deviation N S (X ω))^2) := by
  induction xs with
  | nil => simp [Exec.sumOn]
  | cons ω ws ih =>
    simp only [List.countP_cons,Exec.sumOn,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    by_cases h : 2*(N*X ω) < S
    · have hh := lower_tail_square N S (X ω) h
      simp only [h,decide_true,ite_true,Nat.mul_one]
      omega
    · simp only [h,decide_false,Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.add_zero]
      omega

end Sampling
end SmallDiameterColoring
