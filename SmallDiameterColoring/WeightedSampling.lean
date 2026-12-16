import SmallDiameterColoring.FiniteMoments

namespace SmallDiameterColoring
namespace Sampling

theorem sum_mono {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    Exec.sumOn xs f ≤ Exec.sumOn xs g := by
  induction xs with
  | nil => simp [Exec.sumOn]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [Exec.sumOn,List.map_cons,List.sum_cons] at ht ⊢
    omega

theorem sum_product {α β : Type} (xs : List α) (ys : List β) (f : α → Nat) (g : β → Nat) :
    Exec.sumOn xs f*Exec.sumOn ys g = Exec.sumOn xs (fun x => Exec.sumOn ys (fun y => f x*g y)) := by
  induction xs with
  | nil => simp [Exec.sumOn]
  | cons x xs ih =>
    change (f x+Exec.sumOn xs f)*Exec.sumOn ys g = _
    rw [Nat.add_mul,ih]
    change f x*Exec.sumOn ys g+_ = Exec.sumOn ys (fun y => f x*g y)+_
    rw [sum_scale]
    rfl

theorem weighted_indicator {α : Type} (xs : List α) (p : α → Bool) (C : Nat) :
    Exec.sumOn xs (fun x => if p x then C else 0) = C*xs.countP p := by
  have hf : (fun x => if p x then C else 0) = (fun x => C*(if p x then 1 else 0)) := by
    funext x; cases p x <;> simp
  rw [hf,sum_scale,Exec.sumOn_indicator]

theorem covered_second_sum {Ω I : Type} (outcomes : List Ω) (anchors : List I)
    (weight : I → Nat) (selected : Ω → I → Bool) :
    Exec.sumOn outcomes (fun ω => covered anchors weight selected ω * covered anchors weight selected ω) =
      Exec.sumOn anchors (fun i => Exec.sumOn anchors (fun j =>
        weight i*weight j*outcomes.countP (fun ω => selected ω i && selected ω j))) := by
  have h1 := sum_congr outcomes _ _ (by
    intro ω hω
    exact sum_product anchors anchors (fun i => weight i*(if selected ω i then 1 else 0))
      (fun j => weight j*(if selected ω j then 1 else 0)))
  unfold covered
  rw [h1,Exec.sumOn_swap]
  apply sum_congr
  intro i hi
  rw [Exec.sumOn_swap]
  apply sum_congr
  intro j hj
  have hf : (fun ω => (weight i*(if selected ω i then 1 else 0)) *
      (weight j*(if selected ω j then 1 else 0))) =
      (fun ω => (weight i*weight j)*(if selected ω i && selected ω j then 1 else 0)) := by
    funext ω
    cases selected ω i <;> cases selected ω j <;> simp
  rw [hf,sum_scale,Exec.sumOn_indicator]

-- Exact integer form of Var(X) <= D E(X): N*S2 <= S1^2+D*N*S1.
-- Hypotheses only require pairwise independence, not mutual independence.
theorem weighted_second_moment_bound {Ω I : Type} [DecidableEq I]
    (outcomes : List Ω) (anchors : List I) (weight : I → Nat) (selected : Ω → I → Bool)
    (m D : Nat) (hnd : anchors.Nodup) (hw : ∀ i ∈ anchors, weight i ≤ D)
    (hs : ∀ i ∈ anchors, outcomes.countP (fun ω => selected ω i) = m)
    (hp : ∀ i ∈ anchors, ∀ j ∈ anchors, i ≠ j →
      outcomes.length*outcomes.countP (fun ω => selected ω i && selected ω j) = m*m) :
    outcomes.length*Exec.sumOn outcomes (fun ω => covered anchors weight selected ω * covered anchors weight selected ω) ≤
      (Exec.sumOn outcomes (covered anchors weight selected))*(Exec.sumOn outcomes (covered anchors weight selected))+
      D*outcomes.length*Exec.sumOn outcomes (covered anchors weight selected) := by
  let N := outcomes.length
  let W := Exec.sumOn anchors weight
  let joint := fun i j => outcomes.countP (fun ω => selected ω i && selected ω j)
  have inner : ∀ i ∈ anchors, N*Exec.sumOn anchors (fun j => weight i*weight j*joint i j) ≤
      (m*m*weight i)*W+(N*m)*(weight i*weight i) := by
    intro i hi
    have hpoint : ∀ j ∈ anchors, N*(weight i*weight j*joint i j) ≤
        (m*m*weight i)*weight j+(if i = j then (N*m)*(weight i*weight i) else 0) := by
      intro j hj
      by_cases he : i = j
      · subst j
        have hsame : joint i i = m := by simpa [joint,Bool.and_self] using hs i hi
        rw [hsame]
        simp only [ite_true]
        have heq : N*(weight i*weight i*m) = (N*m)*(weight i*weight i) := by
          simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        rw [heq]
        omega
      · have hpair : N*joint i j = m*m := hp i hi j hj he
        simp only [he,ite_false,Nat.add_zero]
        have heq : N*(weight i*weight j*joint i j) = (N*joint i j)*(weight i*weight j) := by
          simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        rw [heq,hpair]
        simp [Nat.mul_assoc]
    have hh := sum_mono anchors _ _ hpoint
    rw [sum_scale,Exec.sumOn_add,sum_scale] at hh
    have hdiag : Exec.sumOn anchors (fun j => if i = j then (N*m)*(weight i*weight i) else 0) =
        ((N*m)*(weight i*weight i))*anchors.countP (fun j => decide (i = j)) := by
      simpa only [decide_eq_true_eq] using weighted_indicator anchors (fun j => decide (i = j)) ((N*m)*(weight i*weight i))
    rw [hdiag] at hh
    have hc := Capacity.count_nodup_le_one anchors i hnd
    have hm := Nat.mul_le_mul_left ((N*m)*(weight i*weight i)) hc
    simp only [Nat.mul_one] at hm
    exact Nat.le_trans hh (Nat.add_le_add_left hm _)
  have ho := sum_mono anchors _ _ inner
  rw [sum_scale,Exec.sumOn_add] at ho
  have hfirst : Exec.sumOn anchors (fun i => (m*m*weight i)*W) = m*m*(W*W) := by
    have heq : (fun i => (m*m*weight i)*W) = fun i => (m*m*W)*weight i := by
      funext i; simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [heq,sum_scale]
    simp [W,Nat.mul_assoc]
  rw [hfirst,sum_scale] at ho
  have hd := diagonal_weight_bound anchors weight D hw
  have hdm := Nat.mul_le_mul_left (N*m) hd
  have hb : N*Exec.sumOn anchors (fun i => Exec.sumOn anchors (fun j => weight i*weight j*joint i j)) ≤
      m*m*(W*W)+(N*m)*(D*W) := Nat.le_trans ho (Nat.add_le_add_left hdm _)
  rw [covered_second_sum,covered_mean_numerator outcomes anchors weight selected m hs]
  simpa [N,W,joint,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hb

end Sampling
end SmallDiameterColoring
