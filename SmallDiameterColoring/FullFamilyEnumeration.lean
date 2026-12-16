import SmallDiameterColoring.CompositionalCosts
import SmallDiameterColoring.ConcreteSampleSize

namespace SmallDiameterColoring
namespace Sampling

theorem flatMap_length_bound (xs : List α) (f : α → List β) (B : Nat)
    (hf : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hf x (by simp)
    have ht := ih (by intro y hy; exact hf y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem reversal_all_seeds_small {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (r w : Fin n)
    (hm : 0 < Exec.mu s) :
    (Exec.reversalSeeds g s r w (D2.D (Exec.mu s))).length ≤ K*D2.R (Exec.mu s) := by
  have hD : 0 < D2.D (Exec.mu s) := D2.cubeCeil_positive _ (Nat.pow_pos hm)
  have hR : 0 < D2.R (Exec.mu s) := D2.cubeCeil_positive _ hm
  have hb := Exec.reversal_seeds_bound g s r w _ hD
  have hdiv : Exec.mu s/D2.D (Exec.mu s) ≤ D2.R (Exec.mu s) := by
    calc
      _ ≤ (D2.R (Exec.mu s)*D2.D (Exec.mu s))/D2.D (Exec.mu s) := Nat.div_le_div_right (RD_lower _)
      _ = _ := Nat.mul_div_cancel _ hD
  unfold K a
  omega

theorem sampling_all_accepted_small {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (p : Nat) (hp0 : 0 < p) (vertices : List (Fin n))
    (hv : vertices ∈ samplingFamily g s p hp0) : vertices.length ≤ K*D2.R (Exec.mu s) := by
  obtain ⟨r,hr,hlocal⟩ := List.mem_flatMap.mp hv
  obtain ⟨seed,hseed,he⟩ := List.mem_filterMap.mp hlocal
  change (if (sampleUnion g s p hp0 r seed).length ≤ K*D2.R (Exec.mu s)
    then some (sampleUnion g s p hp0 r seed) else none) = some vertices at he
  split at he
  · rename_i hsize
    have heq := Option.some.inj he
    exact heq ▸ hsize
  · exact Option.noConfusion he

theorem fullFamily_all_seeds_small {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (p : Nat) (hp0 : 0 < p) (hm : 0 < Exec.mu s) (vertices : List (Fin n))
    (hv : vertices ∈ fullFamily g s p hp0) : vertices.length ≤ K*D2.R (Exec.mu s) := by
  rcases List.mem_append.mp hv with hi | hs
  · obtain ⟨r,hr,hw⟩ := List.mem_flatMap.mp hi
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hw
    exact reversal_all_seeds_small g s r w hm
  · exact sampling_all_accepted_small g s p hp0 vertices hs

theorem fullFamily_count {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (p : Nat) (hp0 : 0 < p) :
    (fullFamily g s p hp0).length ≤ (Exec.mu s)^2+Exec.mu s*((p*p)*(p*p)) := by
  have hs := flatMap_length_bound (ternaryVertices s)
    (fun r => (doubleSeeds p).filterMap fun seed =>
      if (sampleUnion g s p hp0 r seed).length ≤ K*D2.R (Exec.mu s)
      then some (sampleUnion g s p hp0 r seed) else none)
    ((p*p)*(p*p)) (by
      intro r hr
      exact Nat.le_trans (List.length_filterMap_le _ _) (by rw [doubleSeeds_length]))
  rw [ternaryVertices_length] at hs
  have hi : ((ternaryVertices s).flatMap fun r => (ternaryVertices s).map
      fun w => Exec.reversalSeeds g s r w (D2.D (Exec.mu s))).length = (Exec.mu s)^2 := by
    rw [Exec.length_flatMap_const _ _ (ternaryVertices s).length (by intro r hr; simp),ternaryVertices_length,Nat.pow_two]
  rw [fullFamily,List.length_append,hi]
  exact Nat.add_le_add_left hs _

def rawCandidates {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) : List (Exec.State n) :=
  family.flatMap fun vertices => (colorings vertices).map (Exec.pinChild g s vertices)

theorem rawCandidates_count {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) :
    (rawCandidates g s family).length = (family.flatMap colorings).length := by
  induction family with
  | nil => rfl
  | cons vertices tail ih =>
    simp only [rawCandidates,List.flatMap_cons,List.length_append,List.length_map] at ih ⊢
    rw [ih]

theorem fullFamily_all_guesses_count {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (p : Nat) (hp0 : 0 < p) (hm : 0 < Exec.mu s) :
    (rawCandidates g s (fullFamily g s p hp0)).length ≤
      ((Exec.mu s)^2+Exec.mu s*((p*p)*(p*p)))*3^(K*D2.R (Exec.mu s)) := by
  rw [rawCandidates_count]
  have hb := colorings_batch_bound (fullFamily g s p hp0) (K*D2.R (Exec.mu s))
    (fullFamily_all_seeds_small g s p hp0 hm)
  exact Nat.le_trans hb (Nat.mul_le_mul_right _ (fullFamily_count g s p hp0))

theorem candidate_discard_partition {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) :
    (rawCandidates g s family).length =
      (rawCandidates g s family).countP Exec.reject +
      (rawCandidates g s family).countP (fun t => !Exec.reject t &&
        !decide (32*Exec.mu t+Exec.mu s ≤ 32*Exec.mu s)) + (candidates g s family).length := by
  have partition : ∀ xs : List (Exec.State n), xs.length = xs.countP Exec.reject+
      xs.countP (fun t => !Exec.reject t && !decide (32*Exec.mu t+Exec.mu s ≤ 32*Exec.mu s))+
      xs.countP (progress s) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons t ts ih =>
      cases hr : Exec.reject t <;>
      cases hp : decide (32*Exec.mu t+Exec.mu s ≤ 32*Exec.mu s) <;>
        simp [List.countP_cons,progress,hr,hp] <;> omega
  have hh := partition (rawCandidates g s family)
  simpa only [List.countP_eq_length_filter,rawCandidates,candidates] using hh

theorem kept_children_count {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (p : Nat) (hp0 : 0 < p) (hm : 0 < Exec.mu s) :
    (candidates g s (fullFamily g s p hp0)).length ≤
      ((Exec.mu s)^2+Exec.mu s*((p*p)*(p*p)))*3^(K*D2.R (Exec.mu s)) := by
  exact Nat.le_trans (List.length_filter_le _ _) (fullFamily_all_guesses_count g s p hp0 hm)

def discardedSamplingTrials {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat) (hp0 : 0 < p) :=
  (ternaryVertices s).flatMap fun r =>
    ((doubleSeeds p).filter fun seed => !decide ((sampleUnion g s p hp0 r seed).length ≤ K*D2.R (Exec.mu s))).map
      (fun seed => (r,seed))

theorem sampling_size_discard_partition {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (p : Nat) (hp0 : 0 < p) :
    (samplingFamily g s p hp0).length+(discardedSamplingTrials g s p hp0).length =
      Exec.mu s*((p*p)*(p*p)) := by
  have localPartition : ∀ r : Fin n,
      ((doubleSeeds p).filterMap fun seed =>
        if (sampleUnion g s p hp0 r seed).length ≤ K*D2.R (Exec.mu s)
        then some (sampleUnion g s p hp0 r seed) else none).length+
      ((doubleSeeds p).filter fun seed => !decide ((sampleUnion g s p hp0 r seed).length ≤ K*D2.R (Exec.mu s))).length =
        (doubleSeeds p).length := by
    intro r
    have hx : ∀ xs : List (Seed p × Seed p),
        (xs.filterMap fun seed => if (sampleUnion g s p hp0 r seed).length ≤ K*D2.R (Exec.mu s)
          then some (sampleUnion g s p hp0 r seed) else none).length+
        (xs.filter fun seed => !decide ((sampleUnion g s p hp0 r seed).length ≤ K*D2.R (Exec.mu s))).length = xs.length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons seed tail ih =>
        by_cases hs : (sampleUnion g s p hp0 r seed).length ≤ K*D2.R (Exec.mu s) <;>
          simp [List.filterMap_cons,List.filter_cons,hs,ih] <;> omega
    exact hx _
  have allRoots : ∀ roots : List (Fin n),
      (roots.flatMap fun r => (doubleSeeds p).filterMap fun seed =>
        if (sampleUnion g s p hp0 r seed).length ≤ K*D2.R (Exec.mu s)
        then some (sampleUnion g s p hp0 r seed) else none).length+
      (roots.flatMap fun r => ((doubleSeeds p).filter fun seed =>
        !decide ((sampleUnion g s p hp0 r seed).length ≤ K*D2.R (Exec.mu s))).map (fun seed => (r,seed))).length =
      roots.length*(doubleSeeds p).length := by
    intro roots
    induction roots with
    | nil => simp
    | cons r roots ih =>
      have hp := localPartition r
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  simpa only [ternaryVertices_length,doubleSeeds_length] using allRoots (ternaryVertices s)

end Sampling
end SmallDiameterColoring
