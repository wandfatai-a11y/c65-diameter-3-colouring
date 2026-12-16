import SmallDiameterColoring.D2Structure

namespace SmallDiameterColoring
namespace Exec

def hit {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) : Prop :=
  Dest g s v u ∧ sem s (witness g s v u) c

instance {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) :
    Decidable (hit g s v c u) := by unfold hit; infer_instance

def hits {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) (c : Color) : Nat :=
  (List.finRange n).countP fun u => decide (hit g s v c u)

theorem cover_three {α : Type} (l : List α) (d p q r : α → Bool)
    (h : ∀ u ∈ l, d u = true → p u = true ∨ q u = true ∨ r u = true) :
    l.countP d ≤ l.countP p + l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons u us ih =>
    have ht := ih (by intro a ha; exact h a (by simp [ha]))
    have hh := h u (by simp)
    simp only [List.countP_cons]
    cases hd : d u <;> cases hp : p u <;> cases hq : q u <;> cases hr : r u <;>
      simp_all <;> omega

theorem destinations_covered {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) :
    destCount g s v ≤ hits g s v 0 + hits g s v 1 + hits g s v 2 := by
  apply cover_three
  intro u hu hd
  have hd' : Dest g s v u := of_decide_eq_true hd
  obtain ⟨a,b,hab,h⟩ := (witness_spec g s v u hd').2.2.1
  have ha := (h a).mpr (Or.inl rfl)
  have hh : sem s (witness g s v u) 0 ∨ sem s (witness g s v u) 1 ∨
      sem s (witness g s v u) 2 := by
    by_cases h0 : sem s (witness g s v u) 0
    · exact Or.inl h0
    by_cases h1 : sem s (witness g s v u) 1
    · exact Or.inr (Or.inl h1)
    by_cases h2 : sem s (witness g s v u) 2
    · exact Or.inr (Or.inr h2)
    have hall : ∀ k, ¬ sem s (witness g s v u) k := (forall_colors _).mpr ⟨h0,h1,h2⟩
    exact False.elim (hall a ha)
  rcases hh with h0 | h1 | h2
  · exact Or.inl (decide_eq_true ⟨hd',h0⟩)
  · exact Or.inr (Or.inl (decide_eq_true ⟨hd',h1⟩))
  · exact Or.inr (Or.inr (decide_eq_true ⟨hd',h2⟩))

def bestColor {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) : Color :=
  if hits g s v 0 ≥ hits g s v 1 ∧ hits g s v 0 ≥ hits g s v 2 then 0
  else if hits g s v 1 ≥ hits g s v 2 then 1 else 2

theorem bestColor_progress {n : Nat} (g : EGraph n) (s : State n) (v : Fin n)
    (E : Nat) (h : E ≤ destCount g s v) : E ≤ 3*hits g s v (bestColor g s v) := by
  have hc := destinations_covered g s v
  unfold bestColor
  split
  · rename_i h0; omega
  · rename_i h0
    split <;> omega

def ceilThird (E : Nat) : Nat := (E+2)/3

theorem ceilThird_le_iff (E k : Nat) : ceilThird E ≤ k ↔ E ≤ 3*k := by
  unfold ceilThird
  omega

theorem binary_hit_lost {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n)
    (c : Color) (h : hit g s v c u) (hs : reject (child g s v c) = false) :
    ¬ Ternary (child g s v c) u := by
  have hw := witness_spec g s v u h.1
  obtain ⟨d,hcd,hpair⟩ := binary_other s (witness g s v u) c hw.2.2.1 h.2
  have hsat := (saturate_spec g (assigned s v c)).1
  have hpivot := child_pivot_singleton g s v c hs
  have hnotc := saturated_excludes g _ hsat v (witness g s v u) c hpivot hw.2.2.2.1
  have only : ∀ k, sem (child g s v c) (witness g s v u) k → k = d := by
    intro k hk
    have hk' := child_restricts g s v c _ k hk
    rcases (hpair k).mp hk' with he | he
    · exact False.elim (hnotc (he ▸ hk))
    · exact he
  have present : sem (child g s v c) (witness g s v u) d := by
    by_cases hp : sem (child g s v c) (witness g s v u) d
    · exact hp
    · have hempty : HasEmpty (child g s v c) :=
        ⟨witness g s v u,fun k hk => hp (only k hk ▸ hk)⟩
      have hr := (reject_iff _).mpr hempty
      simp [hs] at hr
  have hsingle : SingletonAt (sem (child g s v c)) (witness g s v u) d := by
    intro k
    exact ⟨only k,fun he => he ▸ present⟩
  exact saturated_no_singleton_ternary g _ hsat _ u d hsingle hw.2.2.2.2

theorem b2_long_progress {n : Nat} (g : EGraph n) (s : State n) (v : Fin n)
    (E : Nat) (he : E ≤ destCount g s v)
    (hs : reject (child g s v (bestColor g s v)) = false) :
    mu (child g s v (bestColor g s v)) + ceilThird E ≤ mu s := by
  have hb : mu (child g s v (bestColor g s v)) + hits g s v (bestColor g s v) ≤ mu s := by
    apply count_disjoint
    · intro u hu hx
      exact decide_eq_true (show Ternary s u from fun k =>
        child_restricts g s v _ u k ((of_decide_eq_true hx : Ternary _ u) k))
    · intro u hu hx
      have hh : hit g s v (bestColor g s v) u := of_decide_eq_true hx
      exact decide_eq_true (witness_spec g s v u hh.1).2.1
    · intro u hu hx
      exact binary_hit_lost g s v u _ (of_decide_eq_true hx.2) hs (of_decide_eq_true hx.1)
  have hc := (ceilThird_le_iff E _).mpr (bestColor_progress g s v E he)
  omega

def excluded {n : Nat} (s : State n) (v : Fin n) (c : Color) : State n :=
  s.filter fun p => decide (p.1 = v → p.2 ≠ c)

theorem excluded_length {n : Nat} (s : State n) (v : Fin n) (c : Color) :
    (excluded s v c).length ≤ s.length := List.length_filter_le _ _

theorem excluded_sem {n : Nat} (s : State n) (v u : Fin n) (c k : Color) :
    sem (excluded s v c) u k ↔ Delete (sem s) v c u k := by
  simp only [sem, excluded, Delete, List.mem_filter, decide_eq_true_eq]

def shortChild {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) (c : Color) : State n :=
  saturate g (excluded s v c)

theorem short_valid {n : Nat} (g : EGraph n) (s : State n) (v : Fin n)
    (c : Color) (f : Coloring n) :
    Valid g.graph (sem (shortChild g s v c)) f ↔ Valid g.graph (sem s) f ∧ f v ≠ c := by
  have hh : Valid g.graph (sem (excluded s v c)) f ↔ Valid g.graph (Delete (sem s) v c) f := by
    constructor
    · intro h; exact ⟨fun u => (excluded_sem s v u c (f u)).mp (h.1 u),h.2⟩
    · intro h; exact ⟨fun u => (excluded_sem s v u c (f u)).mpr (h.1 u),h.2⟩
  exact ((saturate_spec g (excluded s v c)).2.2.2 f).trans (hh.trans (delete_iff _ _ _ _ _))

theorem b2_coverage {n : Nat} (g : EGraph n) (s : State n) (v : Fin n)
    (c : Color) (f : Coloring n) : Valid g.graph (sem s) f ↔
    Valid g.graph (sem (shortChild g s v c)) f ∨ Valid g.graph (sem (child g s v c)) f := by
  constructor
  · intro h
    by_cases hc : f v = c
    · exact Or.inr ((child_valid g s v c f).mpr ⟨h,hc⟩)
    · exact Or.inl ((short_valid g s v c f).mpr ⟨h,hc⟩)
  · rintro (h | h)
    · exact ((short_valid g s v c f).mp h).1
    · exact b1_reconstruction g s v c f h

theorem short_restricts {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    Restricts (sem (shortChild g s v c)) (sem s) := by
  intro u k hk
  exact ((excluded_sem s v u c k).mp ((saturate_spec g (excluded s v c)).2.1 u k hk)).1

theorem b2_short_progress {n : Nat} (g : EGraph n) (s : State n) (v : Fin n)
    (c : Color) (hv : Ternary s v) : mu (shortChild g s v c) + 1 ≤ mu s := by
  have hb : mu (shortChild g s v c) +
      (List.finRange n).countP (fun u => decide (u = v)) ≤ mu s := by
    apply count_disjoint
    · intro u hu hx
      exact decide_eq_true (show Ternary s u from fun k =>
        short_restricts g s v c u k ((of_decide_eq_true hx : Ternary _ u) k))
    · intro u hu hx
      have he : u = v := of_decide_eq_true hx
      exact decide_eq_true (he ▸ hv)
    · intro u hu hx
      have he : u = v := of_decide_eq_true hx.2
      subst u
      have hc := (of_decide_eq_true hx.1 : Ternary (shortChild g s v c) v) c
      have hh := ((excluded_sem s v v c c).mp ((saturate_spec g (excluded s v c)).2.1 v c hc)).2 rfl
      exact hh rfl
  have hp : 0 < (List.finRange n).countP (fun u => decide (u = v)) :=
    List.countP_pos_iff.mpr ⟨v,List.mem_ofFn.mpr ⟨v,rfl⟩,by simp⟩
  omega

def b2Children {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) : List (State n) :=
  [shortChild g s v (bestColor g s v),child g s v (bestColor g s v)].filter fun t => !reject t

theorem b2_children_cover {n : Nat} (g : EGraph n) (s : State n) (v : Fin n)
    (f : Coloring n) : Valid g.graph (sem s) f ↔
    ∃ t ∈ b2Children g s v, Valid g.graph (sem t) f := by
  constructor
  · intro h
    rcases (b2_coverage g s v (bestColor g s v) f).mp h with hh | hh
    · refine ⟨shortChild g s v (bestColor g s v),?_,hh⟩
      simp [b2Children,valid_not_reject g _ f hh]
    · refine ⟨child g s v (bestColor g s v),?_,hh⟩
      simp [b2Children,valid_not_reject g _ f hh]
  · rintro ⟨t,ht,hv⟩
    have h := (List.mem_filter.mp ht).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    apply (b2_coverage g s v (bestColor g s v) f).mpr
    rcases h with rfl | rfl
    · exact Or.inl hv
    · exact Or.inr hv

theorem b2_children_progress {n : Nat} (g : EGraph n) (s : State n) (v : Fin n)
    (E : Nat) (hv : Ternary s v) (he : E ≤ destCount g s v) (t : State n)
    (ht : t ∈ b2Children g s v) : Restricts (sem t) (sem s) ∧
      ((t = shortChild g s v (bestColor g s v) ∧ mu t+1 ≤ mu s) ∨
       (t = child g s v (bestColor g s v) ∧ mu t+ceilThird E ≤ mu s)) := by
  have hh := (List.mem_filter.mp ht)
  have hr : reject t = false := by simpa using hh.2
  have hm := hh.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨short_restricts g s v _,Or.inl ⟨rfl,b2_short_progress g s v _ hv⟩⟩
  · exact ⟨child_restricts g s v _,Or.inr ⟨rfl,b2_long_progress g s v E he hr⟩⟩

theorem b2_reconstruction {n : Nat} (g : EGraph n) (s : State n) (v : Fin n)
    (t : State n) (ht : t ∈ b2Children g s v) (f : Coloring n)
    (hf : Valid g.graph (sem t) f) : Valid g.graph (sem s) f :=
  (b2_children_cover g s v f).mpr ⟨t,ht,hf⟩

def findB2 {n : Nat} (g : EGraph n) (s : State n) (E : Nat) : Option (Fin n) :=
  (List.finRange n).find? fun v => decide (Ternary s v ∧ E ≤ destCount g s v)

theorem findB2_some {n : Nat} (g : EGraph n) (s : State n) (E : Nat) (v : Fin n)
    (h : findB2 g s E = some v) : Ternary s v ∧ E ≤ destCount g s v :=
  of_decide_eq_true (List.find?_eq_some_iff_append.mp h).1

theorem findB2_none {n : Nat} (g : EGraph n) (s : State n) (E : Nat)
    (h : findB2 g s E = none) : NoB2 g s E := by
  intro v hv
  have hh := (List.find?_eq_none.mp h) v (List.mem_ofFn.mpr ⟨v,rfl⟩)
  simp only [decide_eq_true_eq,not_and] at hh
  have := hh hv
  omega

end Exec
end SmallDiameterColoring
