import SmallDiameterColoring.Basic

namespace SmallDiameterColoring
namespace Exec

abbrev State (n : Nat) := List (Fin n × Color)

def sem {n : Nat} (s : State n) : Lists n := fun v c => (v,c) ∈ s

instance {n : Nat} (s : State n) (v : Fin n) (c : Color) :
    Decidable (sem s v c) := inferInstanceAs (Decidable ((v,c) ∈ s))

structure EGraph (n : Nat) where
  edges : List (Fin n × Fin n)
  symm : ∀ {u v}, (u,v) ∈ edges → (v,u) ∈ edges
  irrefl : ∀ u, (u,u) ∉ edges

def EGraph.graph {n : Nat} (g : EGraph n) : Graph n where
  Adj u v := (u,v) ∈ g.edges
  symm := g.symm
  irrefl := g.irrefl

instance {n : Nat} (g : EGraph n) (u v : Fin n) :
    Decidable (g.graph.Adj u v) := inferInstanceAs (Decidable ((u,v) ∈ g.edges))

def atoms (n : Nat) : State n :=
  (List.finRange n).flatMap fun v => (List.finRange 3).map fun c => (v,c)

theorem mem_atoms {n : Nat} (v : Fin n) (c : Color) : (v,c) ∈ atoms n := by
  apply List.mem_flatMap.mpr
  refine ⟨v, List.mem_ofFn.mpr ⟨v,rfl⟩, ?_⟩
  exact List.mem_map.mpr ⟨c, List.mem_ofFn.mpr ⟨c,rfl⟩, rfl⟩

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β)
    (k : Nat) (h : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (by intro b hb; exact h b (by simp [hb]))]
    simp [Nat.add_mul, Nat.add_comm]

theorem atoms_length (n : Nat) : (atoms n).length = 3*n := by
  unfold atoms
  rw [length_flatMap_const _ _ 3 (by intro v hv; simp)]
  simp [Nat.mul_comm]

def encode {n : Nat} (b : Fin n → Color → Bool) : State n :=
  (atoms n).filter fun p => b p.1 p.2

theorem encode_sem {n : Nat} (b : Fin n → Color → Bool) (v : Fin n) (c : Color) :
    sem (encode b) v c ↔ b v c = true := by
  simp [sem, encode, mem_atoms]

theorem encode_length {n : Nat} (b : Fin n → Color → Bool) :
    (encode b).length ≤ 3*n := by
  calc
    (encode b).length ≤ (atoms n).length := List.length_filter_le _ _
    _ = 3*n := atoms_length n

def erase {n : Nat} (s : State n) (v : Fin n) (c : Color) : State n :=
  s.filter fun p => decide (p ≠ (v,c))

theorem erase_sem {n : Nat} (s : State n) (v w : Fin n) (c k : Color) :
    sem (erase s v c) w k ↔ sem s w k ∧ (w,k) ≠ (v,c) := by
  simp only [sem, erase, List.mem_filter, decide_eq_true_eq]

theorem erase_restricts {n : Nat} (s : State n) (v : Fin n) (c : Color) :
    Restricts (sem (erase s v c)) (sem s) := by
  intro w k h
  exact ((erase_sem s v w c k).mp h).1

theorem erase_decreases {n : Nat} (s : State n) (v : Fin n) (c : Color)
    (h : sem s v c) : (erase s v c).length < s.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨(v,c), h, by simp⟩

abbrev Move (n : Nat) := Fin n × Color × Fin n

def Eligible {n : Nat} (g : EGraph n) (s : State n) (t : Move n) : Prop :=
  SingletonAt (sem s) t.1 t.2.1 ∧ g.graph.Adj t.1 t.2.2 ∧ sem s t.2.2 t.2.1

instance {n : Nat} (g : EGraph n) (s : State n) (t : Move n) :
    Decidable (Eligible g s t) := by
  unfold Eligible SingletonAt
  infer_instance

def moves (n : Nat) : List (Move n) :=
  (atoms n).flatMap fun p => (List.finRange n).map fun v => (p.1,p.2,v)

theorem mem_moves {n : Nat} (t : Move n) : t ∈ moves n := by
  rcases t with ⟨u,c,v⟩
  apply List.mem_flatMap.mpr
  refine ⟨(u,c), mem_atoms u c, ?_⟩
  apply List.mem_map.mpr
  exact ⟨v, by simp [List.finRange, List.mem_ofFn], rfl⟩

theorem moves_length (n : Nat) : (moves n).length = 3*n*n := by
  unfold moves
  rw [length_flatMap_const _ _ n (by intro p hp; simp), atoms_length]

def pick {n : Nat} (g : EGraph n) (s : State n) : Option (Move n) :=
  (moves n).find? fun t => decide (Eligible g s t)

theorem pick_some {n : Nat} (g : EGraph n) (s : State n) (t : Move n)
    (h : pick g s = some t) : Eligible g s t := by
  have h' := (List.find?_eq_some_iff_append.mp h).1
  exact of_decide_eq_true h'

def Saturated {n : Nat} (g : EGraph n) (s : State n) : Prop :=
  ∀ t, ¬ Eligible g s t

theorem pick_none {n : Nat} (g : EGraph n) (s : State n)
    (h : pick g s = none) : Saturated g s := by
  intro t
  have ht := (List.find?_eq_none.mp h) t (mem_moves t)
  simpa using ht

theorem erase_valid_iff {n : Nat} (g : EGraph n) (s : State n) (t : Move n)
    (ht : Eligible g s t) (f : Coloring n) :
    Valid g.graph (sem (erase s t.2.2 t.2.1)) f ↔ Valid g.graph (sem s) f := by
  constructor
  · exact valid_of_restricts _ _ _ _ (erase_restricts s _ _)
  · intro h
    refine ⟨?_, h.2⟩
    intro w
    apply (erase_sem s _ w _ (f w)).mpr
    refine ⟨h.1 w, ?_⟩
    intro heq
    have hw : w = t.2.2 := congrArg Prod.fst heq
    have hc : f w = t.2.1 := congrArg Prod.snd heq
    have hu : f t.1 = t.2.1 := (ht.1 _).mp (h.1 _)
    exact h.2 _ _ ht.2.1 (hu.trans (hw ▸ hc).symm)

-- Well-founded recursion: every recursive call actually removes a present atom.
def saturate {n : Nat} (g : EGraph n) (s : State n) : State n :=
  match _h : pick g s with
  | none => s
  | some t => saturate g (erase s t.2.2 t.2.1)
termination_by s.length
decreasing_by exact erase_decreases _ _ _ (pick_some g s t _h).2.2

theorem saturate_spec {n : Nat} (g : EGraph n) (s : State n) :
    Saturated g (saturate g s) ∧
    Restricts (sem (saturate g s)) (sem s) ∧
    (saturate g s).length ≤ s.length ∧
    (∀ f, Valid g.graph (sem (saturate g s)) f ↔ Valid g.graph (sem s) f) := by
  rw [saturate]
  split
  · rename_i h
    exact ⟨pick_none g s h, (by intro v c hv; exact hv), Nat.le_refl _, fun _ => Iff.rfl⟩
  · rename_i t h
    have ht := pick_some g s t h
    have ih := saturate_spec g (erase s t.2.2 t.2.1)
    refine ⟨ih.1, ?_, ?_, ?_⟩
    · intro v c hv
      exact erase_restricts s _ _ v c (ih.2.1 v c hv)
    · exact Nat.le_trans ih.2.2.1 (Nat.le_of_lt (erase_decreases _ _ _ ht.2.2))
    · intro f
      exact (ih.2.2.2 f).trans (erase_valid_iff g s t ht f)
termination_by s.length
decreasing_by
  all_goals apply erase_decreases
  all_goals exact (pick_some _ _ _ ‹pick _ _ = some _›).2.2

def HasEmpty {n : Nat} (s : State n) : Prop := ∃ v : Fin n, ∀ c : Color, ¬ sem s v c

def reject {n : Nat} (s : State n) : Bool :=
  (List.finRange n).any fun v => decide (∀ c : Color, ¬ sem s v c)

theorem reject_iff {n : Nat} (s : State n) : reject s = true ↔ HasEmpty s := by
  simp only [reject, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v,_,hv⟩
    exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨v, List.mem_ofFn.mpr ⟨v,rfl⟩, hv⟩

theorem reject_sound {n : Nat} (g : EGraph n) (s : State n)
    (h : reject s = true) : ¬ ∃ f, Valid g.graph (sem s) f := by
  obtain ⟨v,hv⟩ := (reject_iff s).mp h
  exact empty_list_reject _ _ v hv

theorem saturated_no_singleton_ternary {n : Nat} (g : EGraph n) (s : State n)
    (h : Saturated g s) (u v : Fin n) (c : Color)
    (hu : SingletonAt (sem s) u c) (huv : g.graph.Adj u v) :
    ¬ (∀ k, sem s v k) := by
  intro hv
  exact h (u,c,v) ⟨hu,huv,hv c⟩

end Exec
end SmallDiameterColoring
