import SmallDiameterColoring.CertifiedPrimes

namespace SmallDiameterColoring.D3C65
open Sampling

def strictPrimeC17 (m : Nat) : Option Nat × Nat :=
  let search := findPrimeC (m+1) (List.range (2*m+1))
  (search.1,search.2+2*m+2)

theorem strictPrimeC17_spec (m : Nat) (hm : 0<m) :
    ∃p, (strictPrimeC17 m).1=some p ∧ Nat.Prime p ∧ m<p ∧ p≤2*m := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  cases he : (findPrimeC (m+1) (List.range (2*m+1))).1 with
  | none =>
    exact False.elim (findPrimeC_none (m+1) _ he p (by simp; omega) (by omega) hp)
  | some q =>
    have h := findPrimeC_some (m+1) _ q he
    exact ⟨q,by simpa [strictPrimeC17] using he,h.2.2,by omega,
      by have := List.mem_range.mp h.1; omega⟩

theorem strictPrimeC17_modulus (m : Nat) (hm : 0<m) :
    ∃p, (strictPrimeC17 m).1=some p ∧ PrimeModulus p ∧ m<p ∧ p≤2*m := by
  obtain ⟨p,he,hp,hlo,hhi⟩ := strictPrimeC17_spec m hm
  exact ⟨p,he,natPrime_to_PrimeModulus hp,hlo,hhi⟩

theorem strictPrimeC17_cost (m : Nat) :
    (strictPrimeC17 m).2≤(2*m+1)*(12*m+6)+2*m+3 := by
  have h := findPrimeC_bound (m+1) (2*m) (List.range (2*m+1))
    (by intro p hp; have := List.mem_range.mp hp; omega)
  simp only [List.length_range,←Nat.mul_assoc,Nat.reduceMul] at h
  change (findPrimeC (m+1) (List.range (2*m+1))).2+2*m+2≤_
  omega

end SmallDiameterColoring.D3C65
