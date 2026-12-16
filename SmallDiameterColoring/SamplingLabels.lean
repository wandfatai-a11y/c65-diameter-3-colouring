import SmallDiameterColoring.DeterministicCandidates

namespace SmallDiameterColoring
namespace Sampling

theorem rawLabel_agrees {n : Nat} (s : Exec.State n) (p : Nat) (hp : 0 < p)
    (hbound : Exec.mu s ≤ p) (v : {v : Fin n // Exec.Ternary s v}) :
    rawLabel s p hp v.1 = labelVertex s p hbound v := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (labelVertex s p hbound v).isLt

theorem rawLabel_injective_ternary {n : Nat} (s : Exec.State n) (p : Nat) (hp : 0 < p)
    (hbound : Exec.mu s ≤ p) (u v : Fin n) (hu : Exec.Ternary s u) (hv : Exec.Ternary s v)
    (he : rawLabel s p hp u = rawLabel s p hp v) : u = v := by
  rw [rawLabel_agrees s p hp hbound ⟨u,hu⟩,rawLabel_agrees s p hp hbound ⟨v,hv⟩] at he
  exact congrArg Subtype.val (labelVertex_injective s p hbound ⟨u,hu⟩ ⟨v,hv⟩ he)

theorem sample_single_count {n : Nat} (s : Exec.State n) (p : Nat) (hp : PrimeModulus p)
    (v : Fin n) (cut : Nat) (hc : cut ≤ p) :
    (seeds p).countP (fun seed => decide ((affine (by have := hp.1; omega) seed
      (rawLabel s p (by have := hp.1; omega) v)).val < cut)) = cut*p := by
  exact affine_cut_count hp _ cut hc

theorem sample_pair_count {n : Nat} (s : Exec.State n) (p : Nat) (hp : PrimeModulus p)
    (hb : Exec.mu s ≤ p) (u v : Fin n) (hu : Exec.Ternary s u) (hv : Exec.Ternary s v)
    (hne : u ≠ v) (cut : Nat) (hc : cut ≤ p) :
    (seeds p).countP (fun seed => decide ((affine (by have := hp.1; omega) seed
      (rawLabel s p (by have := hp.1; omega) u)).val < cut) && decide ((affine (by have := hp.1; omega) seed
      (rawLabel s p (by have := hp.1; omega) v)).val < cut)) = cut*cut := by
  apply affine_rectangle_count hp _ _ ?_ cut cut hc hc
  intro he
  exact hne (rawLabel_injective_ternary s p (by have := hp.1; omega) hb u v hu hv he)

end Sampling
end SmallDiameterColoring

