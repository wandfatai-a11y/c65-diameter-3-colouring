import SmallDiameterColoring.SamplingLabels
import SmallDiameterColoring.CenteredVariance

namespace SmallDiameterColoring
namespace Sampling

theorem sample_total_size {n : Nat} (s : Exec.State n) (p : Nat) (hp : PrimeModulus p)
    (vertices : List (Fin n)) (cut : Nat) (hc : cut ≤ p) :
    Exec.sumOn (seeds p) (fun seed =>
      (sample s p (by have := hp.1; omega) vertices seed cut).length) = vertices.length*(cut*p) := by
  have he : (fun seed => (sample s p (by have := hp.1; omega) vertices seed cut).length) =
      (fun seed => vertices.countP (fun v => decide ((affine (by have := hp.1; omega) seed
        (rawLabel s p (by have := hp.1; omega) v)).val < cut))) := by
    funext seed
    exact List.countP_eq_length_filter.symm
  rw [he,missed_sum]
  have ht := sum_congr vertices _ (fun _ => cut*p) (by
    intro v hv
    exact sample_single_count s p hp v cut hc)
  exact ht.trans (sum_constant vertices (cut*p))

theorem colorings_batch_bound {n : Nat} (family : List (List (Fin n))) (B : Nat)
    (hb : ∀ seed ∈ family, seed.length ≤ B) :
    (family.flatMap colorings).length ≤ family.length*3^B := by
  induction family with
  | nil => simp
  | cons seed tail ih =>
    have hs := Nat.pow_le_pow_right (by decide : 0 < 3) (hb seed (by simp))
    have ht := ih (by intro x hx; exact hb x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,colorings_length,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

-- An elementary cubic consequence of the proportional progress filter.
-- This is not a running-time recurrence or a real concavity theorem.
theorem retained_child_cube {n : Nat} (g : Exec.EGraph n) (s t : Exec.State n)
    (family : List (List (Fin n))) (h : t ∈ candidates g s family) :
    (32*Exec.mu t)^3 ≤ (31*Exec.mu s)^3 := by
  have hp : 32*Exec.mu t+Exec.mu s ≤ 32*Exec.mu s := by
    have hh : Exec.reject t = false ∧ 32*Exec.mu t+Exec.mu s ≤ 32*Exec.mu s := by
      simpa [progress] using (List.mem_filter.mp h).2
    exact hh.2
  exact Nat.pow_le_pow_left (by omega) 3

end Sampling
end SmallDiameterColoring

