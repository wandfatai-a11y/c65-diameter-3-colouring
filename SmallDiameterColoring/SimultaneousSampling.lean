import SmallDiameterColoring.FiniteMoments

namespace SmallDiameterColoring
namespace Sampling

theorem missed_sum {Ω T : Type} (outcomes : List Ω) (targets : List T) (miss : Ω → T → Bool) :
    Exec.sumOn outcomes (fun ω => targets.countP (miss ω)) =
      Exec.sumOn targets (fun t => outcomes.countP (fun ω => miss ω t)) := by
  have h1 := sum_congr outcomes
    (fun ω => targets.countP (miss ω))
    (fun ω => Exec.sumOn targets (fun t => if miss ω t then 1 else 0))
    (by intro ω hω; exact (Exec.sumOn_indicator targets (miss ω)).symm)
  rw [h1,Exec.sumOn_swap]
  apply sum_congr
  intro t ht
  exact Exec.sumOn_indicator outcomes _

theorem missed_mean_bound {Ω T : Type} (outcomes : List Ω) (targets : List T) (miss : Ω → T → Bool)
    (hm : ∀ t ∈ targets, 32*outcomes.countP (fun ω => miss ω t) ≤ outcomes.length) :
    32*Exec.sumOn outcomes (fun ω => targets.countP (miss ω)) ≤ targets.length*outcomes.length := by
  rw [missed_sum,← sum_scale]
  exact Exec.sumOn_upper targets _ outcomes.length hm

theorem strict_markov {α : Type} (xs : List α) (value : α → Nat) (T : Nat) :
    T*xs.countP (fun x => decide (T < value x)) ≤ Exec.sumOn xs value := by
  have hm : xs.countP (fun x => decide (T < value x)) ≤ xs.countP (fun x => decide (T ≤ value x)) := by
    apply List.countP_mono_left
    intro x hx h
    exact decide_eq_true (Nat.le_of_lt (of_decide_eq_true h))
  exact Nat.le_trans (Nat.mul_le_mul_left T hm) (weighted_markov xs value T)

theorem small_progress_seed {Ω : Type} (outcomes : List Ω) (missed size : Ω → Nat) (W R : Nat)
    (hN : 0 < outcomes.length) (hW : 0 < W) (hR : 0 < R)
    (hmiss : 32*Exec.sumOn outcomes missed ≤ W*outcomes.length)
    (hsize : Exec.sumOn outcomes size ≤ (6*a+2)*R*outcomes.length) :
    ∃ ω ∈ outcomes, size ω ≤ K*R ∧ 2*missed ω < W := by
  let badProgress := fun ω => decide (W ≤ 2*missed ω)
  let badSize := fun ω => decide (K*R < size ω)
  have hp0 := weighted_markov outcomes (fun ω => 2*missed ω) W
  rw [sum_scale] at hp0
  have hp1 := Nat.mul_le_mul_left 16 hp0
  have hp : 16*outcomes.countP badProgress ≤ outcomes.length := by
    apply Nat.le_of_mul_le_mul_left (c := W) _ hW
    have he : W*(16*outcomes.countP badProgress) = 16*(W*outcomes.countP badProgress) := by
      simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [he]
    exact Nat.le_trans hp1 (by simpa [← Nat.mul_assoc] using hmiss)
  have hs0 := strict_markov outcomes size (K*R)
  have hLR : 0 < (6*a+2)*R := Nat.mul_pos (by unfold a; omega) hR
  have hs : 4*outcomes.countP badSize ≤ outcomes.length := by
    apply Nat.le_of_mul_le_mul_left (c := (6*a+2)*R) _ hLR
    have he : ((6*a+2)*R)*(4*outcomes.countP badSize) = (K*R)*outcomes.countP badSize := by
      simp [K,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [he]
    exact Nat.le_trans hs0 hsize
  classical
  apply Classical.byContradiction
  intro hn
  have hcover := Exec.cover_three outcomes (fun _ => true) badProgress badSize (fun _ => false) (by
    intro ω hω htrue
    by_cases hm : 2*missed ω < W
    · by_cases hsz : size ω ≤ K*R
      · exact False.elim (hn ⟨ω,hω,hsz,hm⟩)
      · apply Or.inr; apply Or.inl
        exact decide_eq_true (show K*R < size ω by omega)
    · apply Or.inl
      exact decide_eq_true (show W ≤ 2*missed ω by omega))
  simp only [List.countP_true,List.countP_false,Function.const,Nat.add_zero] at hcover
  omega

theorem target_progress_twelfth (measure W missed hit : Nat)
    (hW : measure ≤ 6*W) (hmiss : 2*missed < W) (hpartition : missed+hit = W) :
    (measure+11)/12 ≤ hit := by omega

end Sampling
end SmallDiameterColoring
