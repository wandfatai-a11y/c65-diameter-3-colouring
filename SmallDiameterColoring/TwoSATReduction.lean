import SmallDiameterColoring.D2Structure

namespace SmallDiameterColoring
namespace TwoSAT

inductive Domain where
  | empty
  | single (c : Color)
  | pair (a b : Color) (different : a ≠ b)

def contains : Domain → Color → Prop
  | .empty,_ => False
  | .single a,c => c = a
  | .pair a b _,c => c = a ∨ c = b

def nonempty : Domain → Bool
  | .empty => false
  | _ => true

def decode : Domain → Bool → Color
  | .empty,_ => 0
  | .single c,_ => c
  | .pair a b _,t => if t then b else a

def encodeValue : Domain → Color → Bool
  | .pair _ b _,c => c == b
  | _,_ => false

theorem decode_member (d : Domain) (t : Bool) (h : nonempty d = true) :
    contains d (decode d t) := by
  cases d with
  | empty => simp [nonempty] at h
  | single c => rfl
  | pair a b h => cases t <;> simp [decode,contains]

theorem decode_encode (d : Domain) (c : Color) (h : contains d c) :
    decode d (encodeValue d c) = c := by
  cases d with
  | empty => exact False.elim h
  | single a => exact h.symm
  | pair a b hab =>
    rcases h with rfl | rfl <;> simp [encodeValue,decode,hab]

inductive Atom (n : Nat) where
  | constant (b : Bool)
  | literal (v : Fin n) (value : Bool)
  deriving DecidableEq

abbrev Assignment (n : Nat) := Fin n → Bool
abbrev Clause (n : Nat) := Atom n × Atom n
abbrev Formula (n : Nat) := List (Clause n)

def Eval {n : Nat} (a : Assignment n) : Atom n → Prop
  | .constant b => b = true
  | .literal v b => a v = b

def ClauseSat {n : Nat} (a : Assignment n) (cl : Clause n) : Prop := Eval a cl.1 ∨ Eval a cl.2
def Satisfies {n : Nat} (a : Assignment n) (f : Formula n) : Prop := ∀ cl ∈ f, ClauseSat a cl

instance {n : Nat} (a : Assignment n) (t : Atom n) : Decidable (Eval a t) := by
  cases t <;> unfold Eval <;> infer_instance

instance {n : Nat} (a : Assignment n) (t : Clause n) : Decidable (ClauseSat a t) := by
  unfold ClauseSat; infer_instance

instance {n : Nat} (a : Assignment n) (f : Formula n) : Decidable (Satisfies a f) := by
  unfold Satisfies; infer_instance

def avoid {n : Nat} (d : Domain) (v : Fin n) (c : Color) : Atom n :=
  match d with
  | .empty => .constant false
  | .single k => .constant (decide (k ≠ c))
  | .pair x y _ => if c = x then .literal v true
      else if c = y then .literal v false else .constant true

theorem avoid_spec {n : Nat} (d : Domain) (v : Fin n) (c : Color) (a : Assignment n)
    (h : nonempty d = true) : Eval a (avoid d v c) ↔ decode d (a v) ≠ c := by
  cases d with
  | empty => simp [nonempty] at h
  | single k => simp [avoid,Eval,decode]
  | pair x y hxy =>
    by_cases hc : c = x
    · subst c
      cases ha : a v <;> simp [avoid,Eval,decode,ha,hxy,Ne.symm hxy]
    · by_cases hy : c = y
      · subst c
        cases ha : a v <;> simp [avoid,Eval,decode,ha,hxy,Ne.symm hxy]
      · cases ha : a v <;> simp [avoid,Eval,decode,ha,hc,hy,Ne.symm hc,Ne.symm hy]

def reduce {n : Nat} (g : Exec.EGraph n) (d : Fin n → Domain) : Formula n :=
  ((List.finRange n).map fun v => (Atom.constant (nonempty (d v)),Atom.constant false)) ++
  g.edges.flatMap (fun e => (List.finRange 3).map fun c => (avoid (d e.1) e.1 c,avoid (d e.2) e.2 c))

theorem reduce_length {n : Nat} (g : Exec.EGraph n) (d : Fin n → Domain) :
    (reduce g d).length = n+g.edges.length*3 := by
  unfold reduce
  rw [List.length_append, List.length_map,
    Exec.length_flatMap_const _ _ 3 (by intro e he; simp)]
  simp

theorem reduce_size {n : Nat} (g : Exec.EGraph n) (d : Fin n → Domain)
    (he : g.edges.length ≤ n*n) : (reduce g d).length ≤ n+3*n*n := by
  rw [reduce_length]
  have hh := Nat.mul_le_mul_right 3 he
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at hh ⊢
  omega

theorem reduce_nonempty {n : Nat} (g : Exec.EGraph n) (d : Fin n → Domain)
    (a : Assignment n) (h : Satisfies a (reduce g d)) (v : Fin n) : nonempty (d v) = true := by
  have hh := h (Atom.constant (nonempty (d v)),Atom.constant false)
    (List.mem_append_left _ (List.mem_map.mpr ⟨v,List.mem_ofFn.mpr ⟨v,rfl⟩,rfl⟩))
  simpa [ClauseSat,Eval] using hh

theorem reduce_edge_clause {n : Nat} (g : Exec.EGraph n) (d : Fin n → Domain)
    (u v : Fin n) (c : Color) (he : g.graph.Adj u v) :
    (avoid (d u) u c,avoid (d v) v c) ∈ reduce g d := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨(u,v),he,
    List.mem_map.mpr ⟨c,List.mem_ofFn.mpr ⟨c,rfl⟩,rfl⟩⟩

theorem reduction_sound {n : Nat} (g : Exec.EGraph n) (d : Fin n → Domain)
    (a : Assignment n) (h : Satisfies a (reduce g d)) :
    Valid g.graph (fun v c => contains (d v) c) (fun v => decode (d v) (a v)) := by
  have hn := reduce_nonempty g d a h
  refine ⟨fun v => decode_member _ _ (hn v),?_⟩
  intro u v he heq
  have hh := h _ (reduce_edge_clause g d u v (decode (d u) (a u)) he)
  rcases hh with hu | hv
  · exact ((avoid_spec _ _ _ a (hn u)).mp hu) rfl
  · exact ((avoid_spec _ _ _ a (hn v)).mp hv) heq.symm

theorem reduction_complete {n : Nat} (g : Exec.EGraph n) (d : Fin n → Domain)
    (f : Coloring n) (h : Valid g.graph (fun v c => contains (d v) c) f) :
    Satisfies (fun v => encodeValue (d v) (f v)) (reduce g d) := by
  have hn : ∀ v, nonempty (d v) = true := by
    intro v
    have hv := h.1 v
    cases hd : d v <;> simp_all [nonempty,contains]
  have hf : ∀ v, decode (d v) (encodeValue (d v) (f v)) = f v :=
    fun v => decode_encode _ _ (h.1 v)
  intro cl hcl
  rcases List.mem_append.mp hcl with hc | hc
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
    exact Or.inl (hn v)
  · obtain ⟨⟨u,v⟩,he,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hc
    by_cases hu : f u = c
    · apply Or.inr
      apply (avoid_spec _ _ _ _ (hn v)).mpr
      rw [hf]
      intro hv
      exact h.2 u v he (hu.trans hv.symm)
    · apply Or.inl
      apply (avoid_spec _ _ _ _ (hn u)).mpr
      rw [hf]
      exact hu

theorem reduction_equisat {n : Nat} (g : Exec.EGraph n) (d : Fin n → Domain) :
    (∃ a, Satisfies a (reduce g d)) ↔
    ∃ f, Valid g.graph (fun v c => contains (d v) c) f := by
  constructor
  · rintro ⟨a,ha⟩; exact ⟨_,reduction_sound g d a ha⟩
  · rintro ⟨f,hf⟩; exact ⟨_,reduction_complete g d f hf⟩

-- A total executable view; only the all-three case needs the NoTernary premise.
def view {n : Nat} (s : Exec.State n) (v : Fin n) : Domain :=
  if Exec.sem s v 0 then
    if Exec.sem s v 1 then .pair 0 1 (by decide)
    else if Exec.sem s v 2 then .pair 0 2 (by decide) else .single 0
  else if Exec.sem s v 1 then
    if Exec.sem s v 2 then .pair 1 2 (by decide) else .single 1
  else if Exec.sem s v 2 then .single 2 else .empty

theorem view_spec {n : Nat} (s : Exec.State n) (v : Fin n) (h : ¬ Exec.Ternary s v) :
    ∀ c, contains (view s v) c ↔ Exec.sem s v c := by
  refine (Exec.forall_colors (fun c => contains (view s v) c ↔ Exec.sem s v c)).mpr ?_
  by_cases h0 : Exec.sem s v 0 <;> by_cases h1 : Exec.sem s v 1 <;>
    by_cases h2 : Exec.sem s v 2 <;>
    simp_all [view,contains,Exec.Ternary,Exec.forall_colors]

theorem state_reduction_equisat {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : ∀ v, ¬ Exec.Ternary s v) :
    (∃ a, Satisfies a (reduce g (view s))) ↔ ∃ f, Valid g.graph (Exec.sem s) f := by
  rw [reduction_equisat]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f,⟨fun v => (view_spec s v (hs v) (f v)).mp (hf.1 v),hf.2⟩⟩
  · rintro ⟨f,hf⟩
    exact ⟨f,⟨fun v => (view_spec s v (hs v) (f v)).mpr (hf.1 v),hf.2⟩⟩

end TwoSAT
end SmallDiameterColoring
