import SmallDiameterColoring.ConcreteFailure

namespace SmallDiameterColoring
namespace Sampling

theorem double_sum_left (p : Nat) (f : Seed p → Nat) :
    Exec.sumOn (doubleSeeds p) (fun seed => f seed.1) = (seeds p).length*Exec.sumOn (seeds p) f := by
  rw [doubleSeeds,Exec.sumOn_flatMap]
  have hh := sum_congr (seeds p) _ (fun left => (seeds p).length*f left) (by
    intro left hl
    have he : Exec.sumOn ((seeds p).map fun right => (left,right)) (fun seed => f seed.1) =
        Exec.sumOn (seeds p) (fun _ => f left) := by simp only [Exec.sumOn,List.map_map,Function.comp_def]
    exact he.trans (sum_constant _ _))
  exact hh.trans (sum_scale _ _ _)

theorem double_sum_right (p : Nat) (f : Seed p → Nat) :
    Exec.sumOn (doubleSeeds p) (fun seed => f seed.2) = (seeds p).length*Exec.sumOn (seeds p) f := by
  rw [doubleSeeds,Exec.sumOn_flatMap]
  have hh := sum_congr (seeds p)
    (fun left => Exec.sumOn ((seeds p).map fun right => (left,right)) (fun seed => f seed.2))
    (fun _ => Exec.sumOn (seeds p) f) (by
    intro left hl
    simp only [Exec.sumOn,List.map_map,Function.comp_def])
  exact hh.trans (sum_constant _ _)

def sampleUnion {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat) (hp0 : 0 < p)
    (r : Fin n) (seed : Seed p × Seed p) : List (Fin n) :=
  physicalUnion (sample s p hp0 (ternaryVertices s) seed.1 (leftCutoff p (Exec.mu s)))
    (sample s p hp0 (Exec.anchorList g s r) seed.2 (rightCutoff p (Exec.mu s)))

theorem sampleUnion_expected {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat)
    (hp0 : 0 < p) (hp : PrimeModulus p) (hb : Exec.mu s ≤ p) (hl : cutoffM0 ≤ Exec.mu s)
    (r : Fin n) (hb1 : Exec.NoB1 g s (D2.D (Exec.mu s))) :
    Exec.sumOn (doubleSeeds p) (fun seed => (sampleUnion g s p hp0 r seed).length) ≤
      (6*a+2)*D2.R (Exec.mu s)*(doubleSeeds p).length := by
  let measure := Exec.mu s
  let left := fun seed => (sample s p hp0 (ternaryVertices s) seed (leftCutoff p measure)).length
  let right := fun seed => (sample s p hp0 (Exec.anchorList g s r) seed (rightCutoff p measure)).length
  have hm : 0 < measure := by
    have hc : 0 < cutoffM0 := by decide
    omega
  have hcuts := cutoffs_valid p measure hl
  have hL : Exec.sumOn (seeds p) left ≤ (a*D2.R measure+1)*(p*p) := by
    rw [show Exec.sumOn (seeds p) left = measure*(leftCutoff p measure*p) from
      (sample_total_size s p hp _ _ hcuts.1).trans (by rw [ternaryVertices_length])]
    exact left_size_numerator p measure hm hb
  have hR : Exec.sumOn (seeds p) right ≤ (4*a*D2.R measure+1)*(p*p) := by
    rw [show Exec.sumOn (seeds p) right = (Exec.anchorList g s r).length*(rightCutoff p measure*p) from
      sample_total_size s p hp _ _ hcuts.2]
    apply right_size_numerator p measure _ hm hb
    rw [Exec.anchorList_length]
    exact Nat.le_of_lt (hb1 r)
  have hpoint := sum_mono (doubleSeeds p) (fun seed => (sampleUnion g s p hp0 r seed).length)
    (fun seed => left seed.1+right seed.2) (by intro seed hs; exact physicalUnion_length _ _)
  rw [Exec.sumOn_add,double_sum_left,double_sum_right] at hpoint
  have hadd := Nat.add_le_add hL hR
  have hRpos := D2.cubeCeil_positive measure hm
  have hc : (a*D2.R measure+1)+(4*a*D2.R measure+1) ≤ (6*a+2)*D2.R measure := by
    change (a*D2.cubeCeil measure+1)+(4*a*D2.cubeCeil measure+1) ≤ (6*a+2)*D2.cubeCeil measure
    unfold a
    omega
  have hsum : Exec.sumOn (seeds p) left+Exec.sumOn (seeds p) right ≤
      ((6*a+2)*D2.R measure)*(p*p) := by
    apply Nat.le_trans hadd
    simpa only [Nat.add_mul] using Nat.mul_le_mul_right (p*p) hc
  have hh := Nat.le_trans hpoint (by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (seeds p).length hsum)
  simpa [measure,doubleSeeds_length,seeds_length,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

end Sampling
end SmallDiameterColoring
