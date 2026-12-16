import Std

/- Compiled in round 02, with statements unchanged from round 01.
   Finite simple graphs and exact solution preservation.
   No running-time or executable fixed-point claim is made here. -/
namespace SmallDiameterColoring

abbrev Color := Fin 3

structure Graph (n : Nat) where
  Adj : Fin n → Fin n → Prop
  symm : ∀ {u v}, Adj u v → Adj v u
  irrefl : ∀ u, ¬ Adj u u

abbrev Lists (n : Nat) := Fin n → Color → Prop
abbrev Coloring (n : Nat) := Fin n → Color

def Valid {n : Nat} (G : Graph n) (L : Lists n) (f : Coloring n) : Prop :=
  (∀ v, L v (f v)) ∧ (∀ u v, G.Adj u v → f u ≠ f v)

def OrdinaryValid {n : Nat} (G : Graph n) (f : Coloring n) : Prop :=
  ∀ u v, G.Adj u v → f u ≠ f v

def FullLists (n : Nat) : Lists n := fun _ _ => True

def Restricts {n : Nat} (M L : Lists n) : Prop :=
  ∀ v c, M v c → L v c

def Assign {n : Nat} (L : Lists n) (u : Fin n) (c : Color) : Lists n :=
  fun v k => L v k ∧ (v = u → k = c)

def Delete {n : Nat} (L : Lists n) (u : Fin n) (c : Color) : Lists n :=
  fun v k => L v k ∧ (v = u → k ≠ c)

def SingletonAt {n : Nat} (L : Lists n) (u : Fin n) (c : Color) : Prop :=
  ∀ k, L u k ↔ k = c

-- One round deletes c from every neighbor of the singleton vertex u.
def PropagateAt {n : Nat} (G : Graph n) (L : Lists n)
    (u : Fin n) (c : Color) : Lists n :=
  fun v k => L v k ∧ (G.Adj u v → k ≠ c)

theorem ordinary_iff_full {n : Nat} (G : Graph n) (f : Coloring n) :
    Valid G (FullLists n) f ↔ OrdinaryValid G f := by
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨fun _ => True.intro, h⟩

theorem valid_of_restricts {n : Nat} (G : Graph n) (M L : Lists n)
    (f : Coloring n) (hML : Restricts M L) (h : Valid G M f) :
    Valid G L f := by
  exact ⟨fun v => hML v (f v) (h.1 v), h.2⟩

theorem assign_iff {n : Nat} (G : Graph n) (L : Lists n)
    (f : Coloring n) (u : Fin n) (c : Color) :
    Valid G (Assign L u c) f ↔ Valid G L f ∧ f u = c := by
  constructor
  · intro h
    exact ⟨⟨fun v => (h.1 v).1, h.2⟩, (h.1 u).2 rfl⟩
  · intro h
    refine ⟨?_, h.1.2⟩
    intro v
    refine ⟨h.1.1 v, ?_⟩
    intro hv
    subst v
    exact h.2

theorem delete_iff {n : Nat} (G : Graph n) (L : Lists n)
    (f : Coloring n) (u : Fin n) (c : Color) :
    Valid G (Delete L u c) f ↔ Valid G L f ∧ f u ≠ c := by
  constructor
  · intro h
    exact ⟨⟨fun v => (h.1 v).1, h.2⟩, (h.1 u).2 rfl⟩
  · intro h
    refine ⟨?_, h.1.2⟩
    intro v
    refine ⟨h.1.1 v, ?_⟩
    intro hv
    subst v
    exact h.2

theorem branch_cover {n : Nat} (G : Graph n) (L : Lists n)
    (f : Coloring n) (u : Fin n) (c : Color) :
    Valid G L f ↔
      Valid G (Assign L u c) f ∨ Valid G (Delete L u c) f := by
  constructor
  · intro h
    by_cases hc : f u = c
    · exact Or.inl ((assign_iff G L f u c).mpr ⟨h, hc⟩)
    · exact Or.inr ((delete_iff G L f u c).mpr ⟨h, hc⟩)
  · intro h
    cases h with
    | inl ha => exact ((assign_iff G L f u c).mp ha).1
    | inr hd => exact ((delete_iff G L f u c).mp hd).1

theorem empty_list_reject {n : Nat} (G : Graph n) (L : Lists n)
    (u : Fin n) (h : ∀ c, ¬ L u c) : ¬ ∃ f, Valid G L f := by
  intro hf
  obtain ⟨f, hv⟩ := hf
  exact h (f u) (hv.1 u)

theorem propagate_restricts {n : Nat} (G : Graph n) (L : Lists n)
    (u : Fin n) (c : Color) : Restricts (PropagateAt G L u c) L := by
  intro v k h
  exact h.1

theorem propagate_iff {n : Nat} (G : Graph n) (L : Lists n)
    (f : Coloring n) (u : Fin n) (c : Color)
    (hs : SingletonAt L u c) :
    Valid G (PropagateAt G L u c) f ↔ Valid G L f := by
  constructor
  · intro h
    exact valid_of_restricts G (PropagateAt G L u c) L f
      (propagate_restricts G L u c) h
  · intro h
    have hu : f u = c := (hs (f u)).mp (h.1 u)
    refine ⟨?_, h.2⟩
    intro v
    refine ⟨h.1 v, ?_⟩
    intro huv hvc
    exact h.2 u v huv (hu.trans hvc.symm)

-- Finite traces only; this relation does not assert termination or saturation.
inductive Propagation {n : Nat} (G : Graph n) : Lists n → Lists n → Prop where
  | refl (L) : Propagation G L L
  | next {L M : Lists n} (u : Fin n) (c : Color)
      (hs : SingletonAt L u c)
      (tail : Propagation G (PropagateAt G L u c) M) : Propagation G L M

theorem propagation_iff {n : Nat} (G : Graph n) (L M : Lists n)
    (f : Coloring n) (h : Propagation G L M) :
    Valid G M f ↔ Valid G L f := by
  induction h with
  | refl => exact Iff.rfl
  | next u c hs tail ih => exact ih.trans (propagate_iff G _ f u c hs)

#print axioms ordinary_iff_full
#print axioms valid_of_restricts
#print axioms assign_iff
#print axioms delete_iff
#print axioms branch_cover
#print axioms empty_list_reject
#print axioms propagate_restricts
#print axioms propagate_iff
#print axioms propagation_iff

end SmallDiameterColoring
