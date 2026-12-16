import SmallDiameterColoring.IntegratedSearch
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Prime.Int

namespace SmallDiameterColoring
namespace Sampling

theorem natPrime_to_PrimeModulus {p : Nat} (hp : Nat.Prime p) : PrimeModulus p := by
  exact ⟨hp.two_le,fun a b hab => (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hab⟩

theorem bertrand_verified (measure : Nat) (hm : 0 < measure) :
    ∃ p, PrimeModulus p ∧ measure ≤ p ∧ p ≤ 2*measure := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul measure (by omega)
  exact ⟨p,natPrime_to_PrimeModulus hp,Nat.le_of_lt hlo,hhi⟩

def trialCheck (p d : Nat) : Bool := decide (d < 2 ∨ p % d ≠ 0)

-- One unit per word comparison, division/remainder, Boolean or list operation.
-- The counter charges every test, including tests skipped by short circuit.
def trialsC (p : Nat) : List Nat → Bool × Nat
  | [] => (true,1)
  | d::ds => let tail := trialsC p ds; (trialCheck p d && tail.1,tail.2+5)

theorem trialsC_spec (p : Nat) (ds : List Nat) :
    (trialsC p ds).1 = true ↔ ∀ d ∈ ds, d < 2 ∨ p % d ≠ 0 := by
  induction ds with
  | nil => simp [trialsC]
  | cons d ds ih => simp [trialsC,trialCheck,ih]

theorem trialsC_cost (p : Nat) (ds : List Nat) : (trialsC p ds).2 = 5*ds.length+1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [trialsC,ih]; omega

def trialPrimeC (p : Nat) : Bool × Nat :=
  let result := trialsC p (List.range p)
  (decide (2 ≤ p) && result.1,result.2+p+2)

theorem trialPrimeC_spec (p : Nat) : (trialPrimeC p).1 = true ↔ Nat.Prime p := by
  rw [Nat.prime_def_lt']
  simp only [trialPrimeC,Bool.and_eq_true,decide_eq_true_eq,trialsC_spec,List.mem_range]
  constructor
  · rintro ⟨hp,htrial⟩
    refine ⟨hp,?_⟩
    intro d hd hdp hdvd
    have hh := htrial d hdp
    have hz := Nat.mod_eq_zero_of_dvd hdvd
    omega
  · rintro ⟨hp,hprime⟩
    refine ⟨hp,?_⟩
    intro d hd
    by_cases hsmall : d < 2
    · exact Or.inl hsmall
    · exact Or.inr (fun hz => hprime d (by omega) hd (Nat.dvd_of_mod_eq_zero hz))

theorem trialPrimeC_cost (p : Nat) : (trialPrimeC p).2 = 6*p+3 := by
  simp only [trialPrimeC,trialsC_cost,List.length_range]
  omega

def findPrimeC (measure : Nat) : List Nat → Option Nat × Nat
  | [] => (none,1)
  | p::ps =>
    let test := trialPrimeC p
    if measure ≤ p ∧ test.1 = true then (some p,test.2+3)
    else let tail := findPrimeC measure ps; (tail.1,test.2+3+tail.2)

theorem findPrimeC_some (measure : Nat) (ps : List Nat) (p : Nat)
    (h : (findPrimeC measure ps).1 = some p) : p ∈ ps ∧ measure ≤ p ∧ Nat.Prime p := by
  induction ps with
  | nil => simp [findPrimeC] at h
  | cons q qs ih =>
    simp only [findPrimeC] at h
    split at h
    · rename_i htest
      have he : q = p := Option.some.inj h
      subst p
      exact ⟨by simp,htest.1,(trialPrimeC_spec q).mp htest.2⟩
    · have hh := ih h
      exact ⟨List.mem_cons_of_mem _ hh.1,hh.2⟩

theorem findPrimeC_none (measure : Nat) (ps : List Nat)
    (h : (findPrimeC measure ps).1 = none) : ∀ p ∈ ps, measure ≤ p → ¬ Nat.Prime p := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    simp only [findPrimeC] at h
    split at h
    · simp at h
    · rename_i hnot
      intro p hp hlo hprime
      rcases List.mem_cons.mp hp with he | hp
      · subst p
        exact hnot ⟨hlo,(trialPrimeC_spec q).mpr hprime⟩
      · exact ih h p hp hlo hprime

theorem findPrimeC_bound (measure M : Nat) (ps : List Nat) (hp : ∀ p ∈ ps, p ≤ M) :
    (findPrimeC measure ps).2 ≤ ps.length*(6*M+6)+1 := by
  induction ps with
  | nil => simp [findPrimeC]
  | cons p ps ih =>
    have ht := ih (by intro q hq; exact hp q (by simp [hq]))
    have hpp := hp p (by simp)
    simp only [findPrimeC]
    split <;> simp only [trialPrimeC_cost,List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

def primeSearch (measure : Nat) : Nat :=
  ((findPrimeC measure (List.range (2*measure+1))).1).getD 2

theorem primeSearch_spec (measure : Nat) (hm : 0 < measure) :
    Nat.Prime (primeSearch measure) ∧ measure ≤ primeSearch measure ∧ primeSearch measure ≤ 2*measure := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul measure (by omega)
  cases he : (findPrimeC measure (List.range (2*measure+1))).1 with
  | none =>
    exact False.elim (findPrimeC_none measure _ he p (by simp; omega) (by omega) hp)
  | some q =>
    have hh := findPrimeC_some measure _ q he
    have hr : primeSearch measure = q := by simp [primeSearch,he]
    rw [hr]
    exact ⟨hh.2.2,hh.2.1,by have hmem := List.mem_range.mp hh.1; omega⟩

theorem primeSearch_cost (measure : Nat) :
    (findPrimeC measure (List.range (2*measure+1))).2+(2*measure+2) ≤
      (2*measure+1)*(12*measure+6)+2*measure+3 := by
  have hh := findPrimeC_bound measure (2*measure) (List.range (2*measure+1))
    (by intro p hp; have hm := List.mem_range.mp hp; omega)
  simp only [List.length_range,← Nat.mul_assoc,Nat.reduceMul] at hh
  omega

def certifiedModuli (measure : Nat) : Nat := primeSearch (max measure 1)-1

theorem certifiedModuli_adequate (initial : Nat) : ModuliAdequate initial certifiedModuli := by
  intro measure hactive
  have hm : 0 < measure := by have hh := (D2.active_conditions _ _ _ hactive).1; omega
  have hs := primeSearch_spec measure hm
  have he : 1+certifiedModuli measure = primeSearch measure := by
    unfold certifiedModuli
    rw [max_eq_left (by omega : 1 ≤ measure)]
    have hp := hs.1.two_le
    omega
  rw [he]
  exact ⟨natPrime_to_PrimeModulus hs.1,hs.2⟩

def solveD2Executable {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : Option (Coloring n) :=
  solveD2 g s certifiedModuli

theorem solveD2Executable_spec {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hd : Exec.DiameterTwo g) :
    (∀ f, solveD2Executable g s = some f → Valid g.graph (Exec.sem s) f) ∧
    (solveD2Executable g s = none ↔ ¬ ∃ f, Valid g.graph (Exec.sem s) f) :=
  solveD2_spec g s certifiedModuli (certifiedModuli_adequate _) hd

end Sampling
end SmallDiameterColoring

