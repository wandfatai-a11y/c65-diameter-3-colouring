import SmallDiameterColoring.SearchLeaves

namespace SmallDiameterColoring
namespace Sampling

def findB1 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (D : Nat) : Option (Fin n) :=
  (List.finRange n).find? fun v => decide (D ≤ Exec.degreeU g s v)

theorem findB1_some {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (D : Nat) (v : Fin n)
    (h : findB1 g s D = some v) : D ≤ Exec.degreeU g s v :=
  of_decide_eq_true (List.find?_eq_some_iff_append.mp h).1

theorem findB1_none {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (D : Nat)
    (h : findB1 g s D = none) : Exec.NoB1 g s D := by
  intro v
  have hh := List.find?_eq_none.mp h v (List.mem_ofFn.mpr ⟨v,rfl⟩)
  simp only [decide_eq_true_eq] at hh
  omega

def branches {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial p : Nat) (hp0 : 0 < p) :
    List (Exec.State n) :=
  match findB1 g s (D2.D (Exec.mu s)) with
  | some v => (Exec.b1Children g s v).map Prod.snd
  | none => match Exec.findB2 g s (D2.E initial (Exec.mu s)) with
    | some v => Exec.b2Children g s v
    | none => candidates g s (fullFamily g s p hp0)

theorem branches_cover {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial p : Nat)
    (hp0 : 0 < p) (hp : PrimeModulus p) (hb : Exec.mu s ≤ p) (hupper : p ≤ 2*Exec.mu s)
    (hd : Exec.DiameterTwo g) (hs : Exec.Saturated g s) (hne : ¬ Exec.HasEmpty s)
    (ha : D2.Active initial (Exec.mu s) compositionM0) (f : Coloring n) :
    Valid g.graph (Exec.sem s) f ↔ ∃ t ∈ branches g s initial p hp0, Valid g.graph (Exec.sem t) f := by
  unfold branches
  cases he : findB1 g s (D2.D (Exec.mu s)) with
  | some v =>
    simp only
    constructor
    · intro hf
      obtain ⟨c,t,ht,hv⟩ := (Exec.b1_enumerated_coverage g s v f).mp hf
      exact ⟨t,List.mem_map.mpr ⟨(c,t),ht,rfl⟩,hv⟩
    · rintro ⟨t,ht,hv⟩
      obtain ⟨⟨c,t'⟩,hm,heq⟩ := List.mem_map.mp ht
      change t' = t at heq
      subst t
      exact (Exec.b1_enumerated_coverage g s v f).mpr ⟨c,t',hm,hv⟩
  | none =>
    cases hb2 : Exec.findB2 g s (D2.E initial (Exec.mu s)) with
    | some v => exact Exec.b2_children_cover g s v f
    | none =>
      exact fullFamily_candidate_solutions g s initial p hp0 hp hb hupper hd hs hne
        (findB1_none g s _ he) (Exec.findB2_none g s _ hb2) ha f

theorem branches_decrease {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial p : Nat)
    (hp0 : 0 < p) (hm : 0 < Exec.mu s) (t : Exec.State n)
    (ht : t ∈ branches g s initial p hp0) : Exec.mu t < Exec.mu s := by
  have hD : 0 < D2.D (Exec.mu s) := D2.cubeCeil_positive _ (Nat.pow_pos hm)
  unfold branches at ht
  cases he : findB1 g s (D2.D (Exec.mu s)) with
  | some v =>
    simp only [he] at ht
    obtain ⟨⟨c,t'⟩,hmem,heq⟩ := List.mem_map.mp ht
    have hh := (Exec.b1_enumerated_progress g s v _ (findB1_some g s _ v he) c t' hmem).2
    change t' = t at heq
    subst t
    omega
  | none =>
    simp only [he] at ht
    cases hb2 : Exec.findB2 g s (D2.E initial (Exec.mu s)) with
    | some v =>
      simp only [hb2] at ht
      have hv := Exec.findB2_some g s _ v hb2
      have hh := (Exec.b2_children_progress g s v _ hv.1 hv.2 t ht).2
      have hE : 0 < D2.E initial (Exec.mu s) := Nat.lt_of_lt_of_le hD (D2.degree_le_binary_threshold _ _)
      unfold Exec.ceilThird at hh
      rcases hh with hs | hl <;> omega
    | none =>
      simp only [hb2] at ht
      have hh := (candidate_progress g s t _ ht).2
      omega

end Sampling
end SmallDiameterColoring
