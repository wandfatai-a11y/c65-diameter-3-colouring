import SmallDiameterColoring.SearchBranches

namespace SmallDiameterColoring
namespace Sampling

-- A modulus supplier is ordinary numerical input, independent of a coloring.
-- Adequacy is required only in the correctness theorem at active measures.
def ModuliAdequate (initial : Nat) (modulus : Nat → Nat) : Prop :=
  ∀ measure, D2.Active initial measure compositionM0 →
    PrimeModulus (1+modulus measure) ∧ measure ≤ 1+modulus measure ∧ 1+modulus measure ≤ 2*measure

-- Existence only: this theorem does not implement or charge prime generation.
theorem bertrand_supplies_moduli (initial : Nat)
    (bertrand : ∀ measure : Nat, 0 < measure →
      ∃ p, PrimeModulus p ∧ measure ≤ p ∧ p ≤ 2*measure) :
    ∃ modulus, ModuliAdequate initial modulus := by
  classical
  have hex : ∀ measure : Nat, ∃ k : Nat, D2.Active initial measure compositionM0 →
      PrimeModulus (1+k) ∧ measure ≤ 1+k ∧ 1+k ≤ 2*measure := by
    intro measure
    by_cases ha : D2.Active initial measure compositionM0
    · have hc := (D2.active_conditions initial measure compositionM0 ha).1
      have hm : 0 < measure := by omega
      obtain ⟨p,hp,hlo,hhi⟩ := bertrand measure hm
      refine ⟨p-1,?_⟩
      intro hactive
      have he : 1+(p-1) = p := by have hh := hp.1; omega
      rw [he]
      exact ⟨hp,hlo,hhi⟩
    · exact ⟨0,fun h => False.elim (ha h)⟩
  exact ⟨fun measure => Classical.choose (hex measure),
    fun measure ha => Classical.choose_spec (hex measure) ha⟩

def search {n : Nat} (g : Exec.EGraph n) (initial : Nat) (modulus : Nat → Nat) :
    Nat → Exec.State n → Option (Coloring n)
  | 0, _ => none
  | fuel+1, s =>
    let t := Exec.saturate g s
    if Exec.reject t then none
    else if Exec.mu t = 0 then TwoSAT.terminal g t
    else if Exec.mu t ≤ D2.smallCutoff initial compositionM0 then leafSolve g t
    else (branches g t initial (1+modulus (Exec.mu t)) (by omega)).findSome?
      (search g initial modulus fuel)

theorem zero_mu_small {n : Nat} (s : Exec.State n) (hz : Exec.mu s = 0) (v : Fin n) :
    Exec.colorCount s v ≤ 2 := by
  apply (TwoSAT.small_iff_count s v).mp
  intro ht
  have hh : 0 < Exec.mu s := List.countP_pos_iff.mpr
    ⟨v,List.mem_ofFn.mpr ⟨v,rfl⟩,decide_eq_true ht⟩
  omega

theorem search_sound {n : Nat} (g : Exec.EGraph n) (initial : Nat) (modulus : Nat → Nat)
    (fuel : Nat) (s : Exec.State n) (f : Coloring n)
    (h : search g initial modulus fuel s = some f) : Valid g.graph (Exec.sem s) f := by
  induction fuel generalizing s with
  | zero => simp [search] at h
  | succ fuel ih =>
    let t := Exec.saturate g s
    have hback := (Exec.saturate_spec g s).2.2.2 f
    apply hback.mp
    by_cases hr : Exec.reject t = true
    · simp [search,show Exec.reject (Exec.saturate g s) = true from hr] at h
    · have hr0 : Exec.reject t = false := by cases he : Exec.reject t <;> simp_all
      by_cases hz : Exec.mu t = 0
      · dsimp only [t] at hr0 hz
        have he : search g initial modulus (fuel+1) s = TwoSAT.terminal g t := by simp only [search,hr0,Bool.false_eq_true,ite_false,hz,ite_true,t]
        rw [he] at h
        exact TwoSAT.terminal_sound g t (zero_mu_small t hz) f h
      · by_cases hsmall : Exec.mu t ≤ D2.smallCutoff initial compositionM0
        · dsimp only [t] at hr0 hz hsmall
          have he : search g initial modulus (fuel+1) s = leafSolve g t := by simp only [search,hr0,Bool.false_eq_true,ite_false,hz,hsmall,ite_true,t]
          rw [he] at h
          exact leafSolve_sound g t f h
        · dsimp only [t] at hr0 hz hsmall
          have he : search g initial modulus (fuel+1) s =
              (branches g t initial (1+modulus (Exec.mu t)) (by omega)).findSome? (search g initial modulus fuel) := by
            simp only [search,hr0,Bool.false_eq_true,ite_false,hz,hsmall,ite_true,t]
          rw [he] at h
          obtain ⟨u,hu,hanswer⟩ := List.exists_of_findSome?_eq_some h
          have hv := ih u hanswer
          unfold branches at hu
          cases hb1 : findB1 g t (D2.D (Exec.mu t)) with
          | some v =>
            simp only [hb1] at hu
            obtain ⟨⟨c,u'⟩,hm,heq⟩ := List.mem_map.mp hu
            change u' = u at heq
            subst u
            exact (Exec.b1_enumerated_coverage g t v f).mpr ⟨c,u',hm,hv⟩
          | none =>
            simp only [hb1] at hu
            cases hb2 : Exec.findB2 g t (D2.E initial (Exec.mu t)) with
            | some v =>
              simp only [hb2] at hu
              exact Exec.b2_reconstruction g t v u hu f hv
            | none =>
              simp only [hb2] at hu
              exact valid_of_restricts g.graph _ _ f (candidate_restricts g t u _ hu) hv

theorem search_complete {n : Nat} (g : Exec.EGraph n) (initial : Nat) (modulus : Nat → Nat)
    (hmod : ModuliAdequate initial modulus) (hd : Exec.DiameterTwo g)
    (fuel : Nat) (s : Exec.State n) (hbound : Exec.mu s < fuel)
    (hvalid : ∃ f, Valid g.graph (Exec.sem s) f) :
    ∃ f, search g initial modulus fuel s = some f := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    let t := Exec.saturate g s
    obtain ⟨f,hf⟩ := hvalid
    have htf : Valid g.graph (Exec.sem t) f := ((Exec.saturate_spec g s).2.2.2 f).mpr hf
    have hr : Exec.reject t = false := Exec.valid_not_reject g t f htf
    have hmu : Exec.mu t ≤ Exec.mu s := D2.mu_mono s t (Exec.saturate_spec g s).2.1
    by_cases hz : Exec.mu t = 0
    · obtain ⟨answer,ha,hv⟩ := TwoSAT.terminal_complete g t (zero_mu_small t hz) ⟨f,htf⟩
      refine ⟨answer,?_⟩
      dsimp only [t] at hr hz
      simpa only [search,hr,Bool.false_eq_true,ite_false,hz,ite_true,t] using ha
    · by_cases hsmall : Exec.mu t ≤ D2.smallCutoff initial compositionM0
      · obtain ⟨answer,ha⟩ := leafSolve_complete g t ⟨f,htf⟩
        refine ⟨answer,?_⟩
        dsimp only [t] at hr hz hsmall
        simpa only [search,hr,Bool.false_eq_true,ite_false,hz,hsmall,ite_true,t] using ha
      · have hactive : D2.Active initial (Exec.mu t) compositionM0 := by
          unfold D2.Active
          omega
        have hprime := hmod (Exec.mu t) hactive
        have hne : ¬ Exec.HasEmpty t := by intro he; have hh := (Exec.reject_iff t).mpr he; simp [hr] at hh
        obtain ⟨u,hu,huvalid⟩ := (branches_cover g t initial (1+modulus (Exec.mu t)) (by omega)
          hprime.1 hprime.2.1 hprime.2.2 hd (Exec.saturate_spec g s).1 hne hactive f).mp htf
        have hdec := branches_decrease g t initial (1+modulus (Exec.mu t)) (by omega) (by omega) u hu
        obtain ⟨answer,ha⟩ := ih u (by omega) ⟨f,huvalid⟩
        have hsome : ∃ result, (branches g t initial (1+modulus (Exec.mu t)) (by omega)).findSome?
            (search g initial modulus fuel) = some result := by
          cases he : (branches g t initial (1+modulus (Exec.mu t)) (by omega)).findSome?
              (search g initial modulus fuel) with
          | some result => exact ⟨result,rfl⟩
          | none =>
            have hn := List.findSome?_eq_none_iff.mp he u hu
            rw [ha] at hn
            exact Option.noConfusion hn
        obtain ⟨result,hresult⟩ := hsome
        refine ⟨result,?_⟩
        dsimp only [t] at hr hz hsmall
        simpa only [search,hr,Bool.false_eq_true,ite_false,hz,hsmall,ite_true,t] using hresult

def solveD2 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (modulus : Nat → Nat) : Option (Coloring n) :=
  search g (Exec.mu s) modulus (Exec.mu s+1) s

theorem solveD2_spec {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (modulus : Nat → Nat)
    (hmod : ModuliAdequate (Exec.mu s) modulus) (hd : Exec.DiameterTwo g) :
    (∀ f, solveD2 g s modulus = some f → Valid g.graph (Exec.sem s) f) ∧
    (solveD2 g s modulus = none ↔ ¬ ∃ f, Valid g.graph (Exec.sem s) f) := by
  refine ⟨fun f hf => search_sound g _ modulus _ s f hf,?_⟩
  constructor
  · intro hn hv
    obtain ⟨f,hf⟩ := search_complete g _ modulus hmod hd (Exec.mu s+1) s (by omega) hv
    rw [show search g (Exec.mu s) modulus (Exec.mu s+1) s = none from hn] at hf
    exact Option.noConfusion hf
  · intro hn
    cases he : solveD2 g s modulus with
    | none => rfl
    | some f => exact False.elim (hn ⟨f,search_sound g _ modulus _ s f he⟩)

end Sampling
end SmallDiameterColoring
