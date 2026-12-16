import SmallDiameterColoring.Executable

namespace SmallDiameterColoring
namespace Exec

def assigned {n : Nat} (s : State n) (u : Fin n) (c : Color) : State n :=
  s.filter fun p => decide (p.1 = u → p.2 = c)

theorem assigned_length {n : Nat} (s : State n) (u : Fin n) (c : Color) :
    (assigned s u c).length ≤ s.length := List.length_filter_le _ _

theorem assigned_sem {n : Nat} (s : State n) (u v : Fin n) (c k : Color) :
    sem (assigned s u c) v k ↔ Assign (sem s) u c v k := by
  simp only [sem, assigned, List.mem_filter, decide_eq_true_eq, Assign]

theorem assigned_valid {n : Nat} (g : EGraph n) (s : State n) (u : Fin n)
    (c : Color) (f : Coloring n) :
    Valid g.graph (sem (assigned s u c)) f ↔ Valid g.graph (sem s) f ∧ f u = c := by
  have heq : Valid g.graph (sem (assigned s u c)) f ↔
      Valid g.graph (Assign (sem s) u c) f := by
    constructor
    · intro h
      exact ⟨fun v => (assigned_sem s u v c (f v)).mp (h.1 v),h.2⟩
    · intro h
      exact ⟨fun v => (assigned_sem s u v c (f v)).mpr (h.1 v),h.2⟩
  exact heq.trans (assign_iff _ _ _ _ _)

def child {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) (c : Color) : State n :=
  saturate g (assigned s u c)

theorem child_valid {n : Nat} (g : EGraph n) (s : State n) (u : Fin n)
    (c : Color) (f : Coloring n) :
    Valid g.graph (sem (child g s u c)) f ↔ Valid g.graph (sem s) f ∧ f u = c := by
  exact ((saturate_spec g (assigned s u c)).2.2.2 f).trans (assigned_valid g s u c f)

theorem b1_coverage {n : Nat} (g : EGraph n) (s : State n) (u : Fin n)
    (f : Coloring n) :
    Valid g.graph (sem s) f ↔
      ∃ c : Color, sem s u c ∧ Valid g.graph (sem (child g s u c)) f := by
  constructor
  · intro h
    exact ⟨f u,h.1 u,(child_valid g s u (f u) f).mpr ⟨h,rfl⟩⟩
  · rintro ⟨c,_,h⟩
    exact ((child_valid g s u c f).mp h).1

theorem child_restricts {n : Nat} (g : EGraph n) (s : State n)
    (u : Fin n) (c : Color) : Restricts (sem (child g s u c)) (sem s) := by
  intro v k h
  have ha := (saturate_spec g (assigned s u c)).2.1 v k h
  exact ((assigned_sem s u v c k).mp ha).1

theorem child_pivot_singleton {n : Nat} (g : EGraph n) (s : State n)
    (u : Fin n) (c : Color) (hs : reject (child g s u c) = false) :
    SingletonAt (sem (child g s u c)) u c := by
  have he : ¬ HasEmpty (child g s u c) := by
    intro h
    have := (reject_iff _).mpr h
    simp [hs] at this
  have only : ∀ k, sem (child g s u c) u k → k = c := by
    intro k hk
    have ha := (saturate_spec g (assigned s u c)).2.1 u k hk
    exact ((assigned_sem s u u c k).mp ha).2 rfl
  have present : sem (child g s u c) u c := by
    by_cases hc : sem (child g s u c) u c
    · exact hc
    · exact False.elim (he ⟨u,fun k hk => hc (only k hk ▸ hk)⟩)
  intro k
  constructor
  · exact only k
  · intro h
    exact h ▸ present

def Ternary {n : Nat} (s : State n) (v : Fin n) : Prop := ∀ c, sem s v c

instance {n : Nat} (s : State n) (v : Fin n) : Decidable (Ternary s v) := by
  unfold Ternary
  infer_instance

def mu {n : Nat} (s : State n) : Nat :=
  (List.finRange n).countP fun v => decide (Ternary s v)

def degreeU {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) : Nat :=
  (List.finRange n).countP fun v => decide (g.graph.Adj u v ∧ Ternary s v)

theorem count_disjoint {α : Type} (l : List α) (p q r : α → Bool)
    (hp : ∀ v ∈ l, p v = true → r v = true)
    (hq : ∀ v ∈ l, q v = true → r v = true)
    (hd : ∀ v ∈ l, ¬ (p v = true ∧ q v = true)) :
    l.countP p + l.countP q ≤ l.countP r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hi := ih (by intro v hv; exact hp v (by simp [hv]))
      (by intro v hv; exact hq v (by simp [hv]))
      (by intro v hv; exact hd v (by simp [hv]))
    have hpa := hp a (by simp)
    have hqa := hq a (by simp)
    have hda := hd a (by simp)
    simp only [List.countP_cons]
    cases h1 : p a <;> cases h2 : q a <;> cases h3 : r a <;>
      simp_all <;> omega

theorem b1_progress {n : Nat} (g : EGraph n) (s : State n) (u : Fin n)
    (c : Color) (D : Nat) (eligible : D ≤ degreeU g s u)
    (survives : reject (child g s u c) = false) :
    mu (child g s u c) + D ≤ mu s := by
  have hpivot := child_pivot_singleton g s u c survives
  have hsat := (saturate_spec g (assigned s u c)).1
  have hb : mu (child g s u c) + degreeU g s u ≤ mu s := by
    apply count_disjoint
    · intro v hv h
      have ht : Ternary (child g s u c) v := of_decide_eq_true h
      exact decide_eq_true (show Ternary s v from fun k => child_restricts g s u c v k (ht k))
    · intro v hv h
      have ht : g.graph.Adj u v ∧ Ternary s v := of_decide_eq_true h
      exact decide_eq_true ht.2
    · intro v hv h
      have ht : Ternary (child g s u c) v := of_decide_eq_true h.1
      have ha : g.graph.Adj u v ∧ Ternary s v := of_decide_eq_true h.2
      exact saturated_no_singleton_ternary g _ hsat u v c hpivot ha.1 ht
  omega

theorem b1_reconstruction {n : Nat} (g : EGraph n) (s : State n) (u : Fin n)
    (c : Color) (f : Coloring n) (h : Valid g.graph (sem (child g s u c)) f) :
    Valid g.graph (sem s) f := ((child_valid g s u c f).mp h).1

theorem valid_not_reject {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n)
    (h : Valid g.graph (sem s) f) : reject s = false := by
  cases he : reject s with
  | false => rfl
  | true => exact False.elim (reject_sound g s he ⟨f,h⟩)

theorem b1_surviving_coverage {n : Nat} (g : EGraph n) (s : State n) (u : Fin n)
    (f : Coloring n) :
    Valid g.graph (sem s) f ↔ ∃ c : Color, sem s u c ∧
      reject (child g s u c) = false ∧ Valid g.graph (sem (child g s u c)) f := by
  constructor
  · intro h
    obtain ⟨c,hc,hv⟩ := (b1_coverage g s u f).mp h
    exact ⟨c,hc,valid_not_reject g _ f hv,hv⟩
  · rintro ⟨c,hc,_,hv⟩
    exact b1_reconstruction g s u c f hv

def colorCount {n : Nat} (s : State n) (v : Fin n) : Nat :=
  (List.finRange 3).countP fun c => decide (sem s v c)

theorem ternary_iff_count {n : Nat} (s : State n) (v : Fin n) :
    Ternary s v ↔ colorCount s v = 3 := by
  change Ternary s v ↔ (List.finRange 3).countP (fun c => decide (sem s v c)) =
    (List.finRange 3).length
  rw [List.countP_eq_length]
  constructor
  · intro h c hc
    exact decide_eq_true (h c)
  · intro h c
    exact of_decide_eq_true (h c (List.mem_ofFn.mpr ⟨c,rfl⟩))

def b1Children {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) :
    List (Color × State n) :=
  (List.finRange 3).filterMap fun c =>
    if sem s u c then
      let t := child g s u c
      if reject t then none else some (c,t)
    else none

theorem mem_b1Children {n : Nat} (g : EGraph n) (s : State n) (u : Fin n)
    (c : Color) (t : State n) :
    (c,t) ∈ b1Children g s u ↔ sem s u c ∧ reject (child g s u c) = false ∧
      t = child g s u c := by
  unfold b1Children
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k,hk,he⟩
    by_cases hs : sem s u k
    · simp only [hs, ↓reduceDIte, ↓reduceIte] at he
      cases hr : reject (child g s u k) with
      | true => simp [hr] at he
      | false =>
        simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl,ht⟩
        exact ⟨hs,hr,ht.symm⟩
    · simp [hs] at he
  · rintro ⟨hs,hr,rfl⟩
    exact ⟨c,List.mem_ofFn.mpr ⟨c,rfl⟩,by simp [hs,hr]⟩

theorem b1_enumerated_coverage {n : Nat} (g : EGraph n) (s : State n)
    (u : Fin n) (f : Coloring n) : Valid g.graph (sem s) f ↔
    ∃ c t, (c,t) ∈ b1Children g s u ∧ Valid g.graph (sem t) f := by
  constructor
  · intro h
    obtain ⟨c,hc,hr,hv⟩ := (b1_surviving_coverage g s u f).mp h
    exact ⟨c,child g s u c,(mem_b1Children g s u c _).mpr ⟨hc,hr,rfl⟩,hv⟩
  · rintro ⟨c,t,hm,hv⟩
    obtain ⟨_,_,rfl⟩ := (mem_b1Children g s u c t).mp hm
    exact b1_reconstruction g s u c f hv

theorem b1_enumerated_progress {n : Nat} (g : EGraph n) (s : State n)
    (u : Fin n) (D : Nat) (hd : D ≤ degreeU g s u) (c : Color) (t : State n)
    (hm : (c,t) ∈ b1Children g s u) :
    Restricts (sem t) (sem s) ∧ mu t + D ≤ mu s := by
  obtain ⟨_,hr,rfl⟩ := (mem_b1Children g s u c t).mp hm
  exact ⟨child_restricts g s u c,b1_progress g s u c D hd hr⟩

end Exec
end SmallDiameterColoring
