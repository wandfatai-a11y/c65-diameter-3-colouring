import SmallDiameterColoring.CenteredVariance
import SmallDiameterColoring.SimultaneousSampling

namespace SmallDiameterColoring
namespace Sampling

theorem zero_tail_from_moments {Ω : Type} (outcomes : List Ω) (X : Ω → Nat)
    (hmean : 0 < Exec.sumOn outcomes X)
    (hm : outcomes.length*Exec.sumOn outcomes (fun ω => X ω*X ω) ≤
      (Exec.sumOn outcomes X)*(Exec.sumOn outcomes X)+outcomes.length*Exec.sumOn outcomes X) :
    (Exec.sumOn outcomes X)*outcomes.countP (fun ω => decide (X ω = 0)) ≤ outcomes.length*outcomes.length := by
  have hc := centered_bound outcomes X 1 (by simpa using hm)
  let S := Exec.sumOn outcomes X
  have hsub : outcomes.countP (fun ω => decide (X ω = 0)) ≤
      outcomes.countP (fun ω => decide (S*S ≤ (deviation outcomes.length S (X ω))^2)) := by
    apply List.countP_mono_left
    intro ω hω hz
    have he : X ω = 0 := of_decide_eq_true hz
    apply decide_eq_true
    simp [he,deviation,Nat.pow_succ]
  have ht := Nat.le_trans (Nat.mul_le_mul_left (S*S) hsub)
    (weighted_markov outcomes (fun ω => (deviation outcomes.length S (X ω))^2) (S*S))
  have hh := Nat.le_trans ht hc
  apply Nat.le_of_mul_le_mul_left (c := S) _ hmean
  simpa [S,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

theorem right_failure_scale (N D S B : Nat) (hN : 0 < N) (hD : 0 < D)
    (hmean : a*D*N ≤ 12*S) (htail : S*B ≤ 4*D*N*N) : a*B ≤ 48*N := by
  have h1 := Nat.mul_le_mul_right B hmean
  have h2 := Nat.mul_le_mul_left 12 htail
  have hh := Nat.le_trans h1 (by simpa [Nat.mul_assoc] using h2)
  apply Nat.le_of_mul_le_mul_left (c := D*N) _ (Nat.mul_pos hD hN)
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

theorem left_failure_scale (N S B : Nat) (hN : 0 < N)
    (hmean : a*a*N ≤ 24*S) (htail : S*B ≤ N*N) : a*a*B ≤ 24*N := by
  have h1 := Nat.mul_le_mul_right B hmean
  have h2 := Nat.mul_le_mul_left 24 htail
  have hh := Nat.le_trans h1 (by simpa [Nat.mul_assoc] using h2)
  apply Nat.le_of_mul_le_mul_left (c := N) _ hN
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

theorem product_failure_count {L R : Type} (left : List L) (right : List R) (fail : L → R → Bool) :
    (left.flatMap (fun l => right.map (fun r => (l,r)))).countP (fun p => fail p.1 p.2) =
      Exec.sumOn right (fun r => left.countP (fun l => fail l r)) := by
  rw [← Exec.sumOn_indicator]
  rw [Exec.sumOn_flatMap]
  have hmap : Exec.sumOn left (fun l => Exec.sumOn (right.map (fun r => (l,r))) (fun p => if fail p.1 p.2 then 1 else 0)) =
      Exec.sumOn left (fun l => Exec.sumOn right (fun r => if fail l r then 1 else 0)) := by
    apply sum_congr
    intro l hl
    simp only [Exec.sumOn,List.map_map]
    rfl
  rw [hmap,Exec.sumOn_swap]
  apply sum_congr
  intro r hr
  exact Exec.sumOn_indicator left _

-- A generic conditioning lemma. A left failure test may depend on the fixed
-- right seed; only the right marginal is used to define the bad-right event.
theorem mixed_failure_bound {L R : Type} (left : List L) (right : List R)
    (fail : L → R → Bool) (badRight : R → Bool)
    (hr : a*right.countP badRight ≤ 48*right.length)
    (hl : ∀ r ∈ right, badRight r = false → a*a*left.countP (fun l => fail l r) ≤ 24*left.length) :
    a*a*(left.flatMap (fun l => right.map (fun r => (l,r)))).countP (fun p => fail p.1 p.2) ≤
      (48*a+24)*(left.length*right.length) := by
  rw [product_failure_count,← sum_scale]
  have hpoint : ∀ r ∈ right, a*a*left.countP (fun l => fail l r) ≤
      (if badRight r then (a*a)*left.length else 0)+24*left.length := by
    intro r hrr
    cases he : badRight r with
    | false => simpa only [he,Bool.false_eq_true,ite_false,Nat.zero_add] using hl r hrr he
    | true =>
      have hh := Nat.mul_le_mul_left (a*a) (List.countP_le_length (p := fun l => fail l r) (l := left))
      simp only [he,ite_true]
      omega
  have hh := sum_mono right _ _ hpoint
  rw [Exec.sumOn_add,weighted_indicator,sum_constant] at hh
  have hm := Nat.mul_le_mul_left (a*left.length) hr
  have hscaled : (a*a*left.length)*right.countP badRight ≤ (48*a)*(left.length*right.length) := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hm
  have he : right.length*(24*left.length) = 24*(left.length*right.length) := by
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [he] at hh
  have hfinal := Nat.le_trans hh (Nat.add_le_add_right hscaled (24*(left.length*right.length)))
  simpa only [Nat.add_mul] using hfinal

theorem failure_below_one_thirty_second (N B : Nat) (hN : 0 < N)
    (h : a*a*B ≤ (48*a+24)*N) : 32*B < N := by
  have h1 := Nat.mul_le_mul_left 32 h
  have h2 := Nat.mul_lt_mul_of_pos_right original_failure_constants hN
  have hh := Nat.lt_of_le_of_lt h1 (by simpa only [Nat.mul_assoc] using h2)
  have he : (a*a)*(32*B) < (a*a)*N := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
  exact Nat.lt_of_mul_lt_mul_left he

end Sampling
end SmallDiameterColoring
