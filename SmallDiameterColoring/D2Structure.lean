import SmallDiameterColoring.B1
import SmallDiameterColoring.Cost

namespace SmallDiameterColoring
namespace Exec

def Binary {n : Nat} (s : State n) (v : Fin n) : Prop :=
  ∃ a b : Color, a ≠ b ∧ ∀ k, sem s v k ↔ k = a ∨ k = b

instance {n : Nat} (s : State n) (v : Fin n) : Decidable (Binary s v) := by
  unfold Binary
  exact decidable_of_iff
    (∃ a ∈ List.finRange 3, ∃ b ∈ List.finRange 3,
      a ≠ b ∧ ∀ k : Color, sem s v k ↔ k = a ∨ k = b) (by
        constructor
        · rintro ⟨a,_,b,_,h⟩; exact ⟨a,b,h⟩
        · rintro ⟨a,b,h⟩
          exact ⟨a,List.mem_ofFn.mpr ⟨a,rfl⟩,b,List.mem_ofFn.mpr ⟨b,rfl⟩,h⟩)

theorem three_colors (a b c k : Color) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    k = a ∨ k = b ∨ k = c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hk := k.isLt
  apply Decidable.byContradiction
  intro h
  simp only [not_or] at h
  have hab' : a.val ≠ b.val := fun he => hab (Fin.ext he)
  have hac' : a.val ≠ c.val := fun he => hac (Fin.ext he)
  have hbc' : b.val ≠ c.val := fun he => hbc (Fin.ext he)
  have hka : k.val ≠ a.val := fun he => h.1 (Fin.ext he)
  have hkb : k.val ≠ b.val := fun he => h.2.1 (Fin.ext he)
  have hkc : k.val ≠ c.val := fun he => h.2.2 (Fin.ext he)
  omega

theorem binary_other {n : Nat} (s : State n) (v : Fin n) (c : Color)
    (hb : Binary s v) (hc : sem s v c) :
    ∃ d, c ≠ d ∧ ∀ k, sem s v k ↔ k = c ∨ k = d := by
  obtain ⟨a,b,hab,h⟩ := hb
  rcases (h c).mp hc with rfl | rfl
  · exact ⟨b,hab,h⟩
  · refine ⟨a,Ne.symm hab,?_⟩
    intro k
    exact (h k).trans (or_comm)

theorem nonempty_nonsingleton_binary {n : Nat} (s : State n) (v : Fin n)
    (hne : ¬ (∀ c, ¬ sem s v c)) (hnt : ¬ Ternary s v)
    (hns : ∀ c, ¬ SingletonAt (sem s) v c) : Binary s v := by
  have ha : ∃ a : Color, sem s v a := by
    by_cases h0 : sem s v 0
    · exact ⟨0,h0⟩
    by_cases h1 : sem s v 1
    · exact ⟨1,h1⟩
    by_cases h2 : sem s v 2
    · exact ⟨2,h2⟩
    exact False.elim (hne ((forall_colors _).mpr ⟨h0,h1,h2⟩))
  obtain ⟨a,ha⟩ := ha
  have hb : ∃ b : Color, sem s v b ∧ b ≠ a := by
    by_cases h : ∃ b : Color, sem s v b ∧ b ≠ a
    · exact h
    · apply False.elim
      apply hns a
      intro k
      constructor
      · intro hk
        by_cases he : k = a
        · exact he
        · exact False.elim (h ⟨k,hk,he⟩)
      · intro he; exact he ▸ ha
  obtain ⟨b,hb,hba⟩ := hb
  refine ⟨a,b,Ne.symm hba,?_⟩
  intro k
  constructor
  · intro hk
    by_cases hka : k = a
    · exact Or.inl hka
    by_cases hkb : k = b
    · exact Or.inr hkb
    exact False.elim (hnt (fun t => by
      rcases three_colors a b k t (Ne.symm hba) (Ne.symm hka) (Ne.symm hkb) with h | h | h
      · exact h ▸ ha
      · exact h ▸ hb
      · exact h ▸ hk))
  · rintro (h | h)
    · exact h ▸ ha
    · exact h ▸ hb

theorem saturated_excludes {n : Nat} (g : EGraph n) (s : State n)
    (hs : Saturated g s) (u v : Fin n) (c : Color)
    (hu : SingletonAt (sem s) u c) (ha : g.graph.Adj u v) : ¬ sem s v c := by
  intro hc
  exact hs (u,c,v) ⟨hu,ha,hc⟩

def BinaryPath {n : Nat} (g : EGraph n) (s : State n) (v u x : Fin n) : Prop :=
  u ≠ v ∧ Ternary s u ∧ Binary s x ∧ g.graph.Adj v x ∧ g.graph.Adj x u

instance {n : Nat} (g : EGraph n) (s : State n) (v u x : Fin n) :
    Decidable (BinaryPath g s v u x) := by unfold BinaryPath; infer_instance

def Dest {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n) : Prop :=
  (List.finRange n).any (fun x => decide (BinaryPath g s v u x)) = true

instance {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n) :
    Decidable (Dest g s v u) := inferInstanceAs (Decidable (_ = true))

theorem dest_iff {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n) :
    Dest g s v u ↔ ∃ x, BinaryPath g s v u x := by
  simp only [Dest,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,_,h⟩; exact ⟨x,h⟩
  · rintro ⟨x,h⟩; exact ⟨x,List.mem_ofFn.mpr ⟨x,rfl⟩,h⟩

def witness {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n) : Fin n :=
  ((List.finRange n).find? (fun x => decide (BinaryPath g s v u x))).getD v

theorem witness_spec {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n)
    (h : Dest g s v u) : BinaryPath g s v u (witness g s v u) := by
  unfold witness
  cases he : (List.finRange n).find? (fun x => decide (BinaryPath g s v u x)) with
  | some x => exact of_decide_eq_true (List.find?_eq_some_iff_append.mp he).1
  | none =>
    obtain ⟨x,hx⟩ := (dest_iff g s v u).mp h
    have hh := (List.find?_eq_none.mp he) x (List.mem_ofFn.mpr ⟨x,rfl⟩)
    simp [hx] at hh

theorem binary_not_ternary {n : Nat} (s : State n) (v : Fin n)
    (hb : Binary s v) : ¬ Ternary s v := by
  obtain ⟨a,b,hab,h⟩ := hb
  intro ht
  have h0 := (h 0).mp (ht 0)
  have h1 := (h 1).mp (ht 1)
  have h2 := (h 2).mp (ht 2)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;>
    have hh0 := congrArg Fin.val h0 <;> have hh1 := congrArg Fin.val h1 <;>
    have hh2 := congrArg Fin.val h2 <;> omega

theorem binary_path_distinct {n : Nat} (g : EGraph n) (s : State n)
    (v u x : Fin n) (h : BinaryPath g s v u x) : x ≠ v ∧ x ≠ u ∧ u ≠ v := by
  exact ⟨fun he => g.irrefl v (he ▸ h.2.2.2.1),
    fun he => g.irrefl u (he ▸ h.2.2.2.2),h.1⟩

def destCount {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) : Nat :=
  (List.finRange n).countP fun u => decide (Dest g s v u)

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨x,_,hx⟩ := List.mem_map.mp hm
      have he := congrArg Fin.val hx
      simp at he
    · exact ih.map Fin.succ (by intro a b hab he; exact hab (Fin.succ_inj.mp he))

def destinations {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun u => decide (Dest g s v u)

theorem destinations_nodup {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) :
    (destinations g s v).Nodup := (finRange_nodup n).filter _

theorem destinations_length {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) :
    (destinations g s v).length = destCount g s v :=
  List.countP_eq_length_filter.symm

def RadiusTwo {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n) : Prop :=
  u = v ∨ g.graph.Adj v u ∨ ∃ x, Ternary s x ∧ g.graph.Adj v x ∧ g.graph.Adj x u

def DiameterTwo {n : Nat} (g : EGraph n) : Prop :=
  ∀ v u, v ≠ u → g.graph.Adj v u ∨ ∃ x, g.graph.Adj v x ∧ g.graph.Adj x u

instance {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n) :
    Decidable (RadiusTwo g s v u) := by
  unfold RadiusTwo
  exact decidable_of_iff
    (u = v ∨ g.graph.Adj v u ∨ ∃ x ∈ List.finRange n,
      Ternary s x ∧ g.graph.Adj v x ∧ g.graph.Adj x u) (by
        constructor
        · rintro (h | h | ⟨x,_,hx⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨x,hx⟩)
        · rintro (h | h | ⟨x,hx⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨x,List.mem_ofFn.mpr ⟨x,rfl⟩,hx⟩))

theorem outside_ball_destination {n : Nat} (g : EGraph n) (s : State n)
    (hd : DiameterTwo g) (hs : Saturated g s) (hne : ¬ HasEmpty s)
    (v u : Fin n) (hv : Ternary s v) (hu : Ternary s u)
    (hout : ¬ RadiusTwo g s v u) : Dest g s v u := by
  have huv : u ≠ v := fun h => hout (Or.inl h)
  have hnotedge : ¬ g.graph.Adj v u := fun h => hout (Or.inr (Or.inl h))
  rcases hd v u (Ne.symm huv) with he | ⟨x,hvx,hxu⟩
  · exact False.elim (hnotedge he)
  · apply (dest_iff g s v u).mpr
    refine ⟨x,huv,hu,?_,hvx,hxu⟩
    apply nonempty_nonsingleton_binary
    · intro he; exact hne ⟨x,he⟩
    · intro hx; exact hout (Or.inr (Or.inr ⟨x,hx,hvx,hxu⟩))
    · intro c hc
      exact saturated_no_singleton_ternary g s hs x v c hc (g.symm hvx) hv

def NoB1 {n : Nat} (g : EGraph n) (s : State n) (D : Nat) : Prop :=
  ∀ v, degreeU g s v < D

def NoB2 {n : Nat} (g : EGraph n) (s : State n) (E : Nat) : Prop :=
  ∀ v, Ternary s v → destCount g s v < E

theorem ternary_degree_bound {n : Nat} (g : EGraph n) (s : State n) (D : Nat)
    (h : NoB1 g s D) (v : Fin n) (_hv : Ternary s v) : degreeU g s v < D := h v

theorem outside_ball_bound {n : Nat} (g : EGraph n) (s : State n) (E : Nat)
    (hd : DiameterTwo g) (hs : Saturated g s) (hne : ¬ HasEmpty s)
    (hb : NoB2 g s E) (v : Fin n) (hv : Ternary s v)
    (outside : Fin n → Bool)
    (ho : ∀ u, outside u = true ↔ Ternary s u ∧ ¬ RadiusTwo g s v u) :
    (List.finRange n).countP outside < E := by
  have hh := List.countP_mono_left (l := List.finRange n)
    (p := outside) (q := fun u => decide (Dest g s v u)) (by
      intro u hu hout
      have hx := (ho u).mp hout
      exact decide_eq_true (outside_ball_destination g s hd hs hne v u hv hx.1 hx.2))
  exact Nat.lt_of_le_of_lt hh (hb v hv)

def outsideCount {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) : Nat :=
  (List.finRange n).countP fun u => decide (Ternary s u ∧ ¬ RadiusTwo g s v u)

theorem d2_ball {n : Nat} (g : EGraph n) (s : State n) (D E : Nat)
    (hd : DiameterTwo g) (hs : Saturated g s) (hne : ¬ HasEmpty s)
    (h1 : NoB1 g s D) (h2 : NoB2 g s E) :
    ∀ v, Ternary s v → degreeU g s v < D ∧ outsideCount g s v < E := by
  intro v hv
  exact ⟨h1 v, outside_ball_bound g s E hd hs hne h2 v hv _
    (by intro u; exact decide_eq_true_iff)⟩

end Exec
end SmallDiameterColoring
