import SmallDiameterColoring.TwoSATReduction

namespace SmallDiameterColoring
namespace TwoSAT

def atomUniverse (n : Nat) : List (Atom n) :=
  [.constant false,.constant true] ++
  (List.finRange n).flatMap (fun v => [.literal v false,.literal v true])

theorem atom_mem_universe {n : Nat} (t : Atom n) : t ∈ atomUniverse n := by
  cases t with
  | constant b => cases b <;> simp [atomUniverse]
  | literal v b =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨v,List.mem_ofFn.mpr ⟨v,rfl⟩,by cases b <;> simp⟩

theorem atomUniverse_length (n : Nat) : (atomUniverse n).length = 2+2*n := by
  simp only [atomUniverse,List.length_append]
  rw [Exec.length_flatMap_const _ _ 2 (by intro v hv; rfl)]
  simp [Nat.mul_comm]

def clauseUniverse (n : Nat) : Formula n :=
  (atomUniverse n).flatMap fun p => (atomUniverse n).map fun q => (p,q)

theorem clause_mem_universe {n : Nat} (cl : Clause n) : cl ∈ clauseUniverse n := by
  exact List.mem_flatMap.mpr ⟨cl.1,atom_mem_universe _,List.mem_map.mpr ⟨cl.2,atom_mem_universe _,rfl⟩⟩

theorem clauseUniverse_length (n : Nat) : (clauseUniverse n).length = (2+2*n)*(2+2*n) := by
  unfold clauseUniverse
  rw [Exec.length_flatMap_const _ _ (atomUniverse n).length (by intro p hp; simp),atomUniverse_length]

def canonical {n : Nat} (f : Formula n) : Formula n :=
  (clauseUniverse n).filter fun cl => decide (cl ∈ f)

theorem canonical_mem {n : Nat} (f : Formula n) (cl : Clause n) :
    cl ∈ canonical f ↔ cl ∈ f := by simp [canonical,clause_mem_universe]

theorem canonical_sat {n : Nat} (f : Formula n) (a : Assignment n) :
    Satisfies a (canonical f) ↔ Satisfies a f := by
  constructor
  · intro h cl hc; exact h cl ((canonical_mem f cl).mpr hc)
  · intro h cl hc; exact h cl ((canonical_mem f cl).mp hc)

theorem canonical_length {n : Nat} (f : Formula n) :
    (canonical f).length ≤ (2+2*n)*(2+2*n) := by
  calc
    _ ≤ (clauseUniverse n).length := List.length_filter_le _ _
    _ = _ := clauseUniverse_length n

inductive Role (n : Nat) where
  | pivot (b : Bool)
  | rest (t : Atom n)

def lower {n : Nat} : Atom (n+1) → Role n
  | .constant b => .rest (.constant b)
  | .literal v b => Fin.cases (.pivot b) (fun w => .rest (.literal w b)) v

inductive Piece (n : Nat) where
  | base (cl : Clause n)
  | positive (t : Atom n)
  | negative (t : Atom n)
  | taut

def splitClause {n : Nat} (cl : Clause (n+1)) : Piece n :=
  match lower cl.1,lower cl.2 with
  | .rest p,.rest q => .base (p,q)
  | .pivot true,.rest q | .rest q,.pivot true => .positive q
  | .pivot false,.rest q | .rest q,.pivot false => .negative q
  | .pivot true,.pivot true => .positive (.constant false)
  | .pivot false,.pivot false => .negative (.constant false)
  | _,_ => .taut

def extend {n : Nat} (b : Bool) (a : Assignment n) : Assignment (n+1) := Fin.cases b a

def RoleSat {n : Nat} (b : Bool) (a : Assignment n) : Role n → Prop
  | .pivot c => b = c
  | .rest t => Eval a t

theorem lower_spec {n : Nat} (t : Atom (n+1)) (b : Bool) (a : Assignment n) :
    Eval (extend b a) t ↔ RoleSat b a (lower t) := by
  cases t with
  | constant c => rfl
  | literal v c =>
    refine Fin.cases ?_ (fun w => ?_) v <;> rfl

def PieceSat {n : Nat} (b : Bool) (a : Assignment n) : Piece n → Prop
  | .base cl => ClauseSat a cl
  | .positive t => b = true ∨ Eval a t
  | .negative t => b = false ∨ Eval a t
  | .taut => True

theorem splitClause_spec {n : Nat} (cl : Clause (n+1)) (b : Bool) (a : Assignment n) :
    ClauseSat (extend b a) cl ↔ PieceSat b a (splitClause cl) := by
  simp only [ClauseSat,lower_spec]
  unfold splitClause
  cases h1 : lower cl.1 with
  | pivot p => cases h2 : lower cl.2 with
    | pivot q => cases p <;> cases q <;> cases b <;> simp [PieceSat,RoleSat,Eval]
    | rest t => cases p <;> simp [PieceSat,RoleSat,or_comm]
  | rest t => cases h2 : lower cl.2 with
    | pivot q => cases q <;> simp [PieceSat,RoleSat,or_comm]
    | rest u => rfl

def bases {n : Nat} (f : Formula (n+1)) : Formula n :=
  f.filterMap fun cl => match splitClause cl with | .base b => some b | _ => none
def positives {n : Nat} (f : Formula (n+1)) : List (Atom n) :=
  f.filterMap fun cl => match splitClause cl with | .positive b => some b | _ => none
def negatives {n : Nat} (f : Formula (n+1)) : List (Atom n) :=
  f.filterMap fun cl => match splitClause cl with | .negative b => some b | _ => none

def AllAtoms {n : Nat} (a : Assignment n) (ts : List (Atom n)) : Prop := ∀ t ∈ ts, Eval a t
instance {n : Nat} (a : Assignment n) (ts : List (Atom n)) : Decidable (AllAtoms a ts) := by
  unfold AllAtoms; infer_instance

theorem satisfies_cons {n : Nat} (a : Assignment n) (cl : Clause n) (f : Formula n) :
    Satisfies a (cl::f) ↔ ClauseSat a cl ∧ Satisfies a f := by
  constructor
  · intro h; exact ⟨h cl (by simp),fun c hc => h c (by simp [hc])⟩
  · rintro ⟨h,hs⟩ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h
    · exact hs c hc

theorem allAtoms_cons {n : Nat} (a : Assignment n) (t : Atom n) (ts : List (Atom n)) :
    AllAtoms a (t::ts) ↔ Eval a t ∧ AllAtoms a ts := by
  constructor
  · intro h; exact ⟨h t (by simp),fun c hc => h c (by simp [hc])⟩
  · rintro ⟨h,hs⟩ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h
    · exact hs c hc

theorem bases_cons {n : Nat} (cl : Clause (n+1)) (fs : Formula (n+1)) :
    bases (cl::fs) = match splitClause cl with | .base b => b::bases fs | _ => bases fs := by
  cases he : splitClause cl <;> simp [bases,List.filterMap_cons,he]

theorem positives_cons {n : Nat} (cl : Clause (n+1)) (fs : Formula (n+1)) :
    positives (cl::fs) = match splitClause cl with | .positive b => b::positives fs | _ => positives fs := by
  cases he : splitClause cl <;> simp [positives,List.filterMap_cons,he]

theorem negatives_cons {n : Nat} (cl : Clause (n+1)) (fs : Formula (n+1)) :
    negatives (cl::fs) = match splitClause cl with | .negative b => b::negatives fs | _ => negatives fs := by
  cases he : splitClause cl <;> simp [negatives,List.filterMap_cons,he]

theorem split_formula {n : Nat} (f : Formula (n+1)) (b : Bool) (a : Assignment n) :
    Satisfies (extend b a) f ↔ Satisfies a (bases f) ∧
    (b = true ∨ AllAtoms a (positives f)) ∧ (b = false ∨ AllAtoms a (negatives f)) := by
  induction f with
  | nil => simp [Satisfies,bases,positives,negatives,AllAtoms]
  | cons cl fs ih =>
    rw [satisfies_cons,splitClause_spec,ih,bases_cons,positives_cons,negatives_cons]
    cases he : splitClause cl <;> cases b <;>
      simp only [he,PieceSat,satisfies_cons,allAtoms_cons,Bool.false_eq_true,Bool.true_eq_false,
        true_or,false_or,or_true,or_false,and_true,true_and,and_false,false_and,and_assoc,
        and_left_comm,and_comm]

def eliminate {n : Nat} (f : Formula (n+1)) : Formula n :=
  bases f ++ (positives f).flatMap (fun p => (negatives f).map (fun q => (p,q)))

theorem cross_sat {n : Nat} (ps qs : List (Atom n)) (a : Assignment n) :
    Satisfies a (ps.flatMap (fun p => qs.map (fun q => (p,q)))) ↔
      AllAtoms a ps ∨ AllAtoms a qs := by
  constructor
  · intro h
    by_cases hp : AllAtoms a ps
    · exact Or.inl hp
    · apply Or.inr
      intro q hq
      by_cases hq' : Eval a q
      · exact hq'
      · apply False.elim
        apply hp
        intro p hpm
        have hh := h (p,q) (List.mem_flatMap.mpr ⟨p,hpm,List.mem_map.mpr ⟨q,hq,rfl⟩⟩)
        exact hh.resolve_right hq'
  · intro h cl hc
    obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    rcases h with h | h
    · exact Or.inl (h p hp)
    · exact Or.inr (h q hq)

theorem eliminate_spec {n : Nat} (f : Formula (n+1)) (a : Assignment n) :
    Satisfies a (eliminate f) ↔ Satisfies a (bases f) ∧
      (AllAtoms a (positives f) ∨ AllAtoms a (negatives f)) := by
  have hsplit : Satisfies a (eliminate f) ↔ Satisfies a (bases f) ∧
      Satisfies a ((positives f).flatMap fun p => (negatives f).map fun q => (p,q)) := by
    constructor
    · intro h
      exact ⟨fun cl hc => h cl (List.mem_append_left _ hc),
        fun cl hc => h cl (List.mem_append_right _ hc)⟩
    · rintro ⟨hb,hc⟩ cl hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hb cl hm
      · exact hc cl hm
  exact hsplit.trans (and_congr_right (fun _ => cross_sat _ _ a))

def pickPivot {n : Nat} (f : Formula (n+1)) (a : Assignment n) : Bool :=
  if AllAtoms a (positives f) then false else true

theorem reconstruct {n : Nat} (f : Formula (n+1)) (a : Assignment n)
    (h : Satisfies a (eliminate f)) : Satisfies (extend (pickPivot f a) a) f := by
  obtain ⟨hb,hp | hn⟩ := (eliminate_spec f a).mp h
  · apply (split_formula f _ a).mpr
    simp [pickPivot,hp,hb]
  · apply (split_formula f _ a).mpr
    by_cases hp : AllAtoms a (positives f) <;> simp [pickPivot,hp,hb,hn]

theorem eliminate_complete {n : Nat} (f : Formula (n+1)) (b : Bool) (a : Assignment n)
    (h : Satisfies (extend b a) f) : Satisfies a (eliminate f) := by
  have hh := (split_formula f b a).mp h
  apply (eliminate_spec f a).mpr
  cases b <;> simp_all

def solve : (n : Nat) → Formula n → Option (Assignment n)
  | 0,f => if Satisfies (fun v => Fin.elim0 v) f then some (fun v => Fin.elim0 v) else none
  | n+1,f =>
      match solve n (canonical (eliminate f)) with
      | none => none
      | some a => some (extend (pickPivot f a) a)

theorem solve_spec (n : Nat) (f : Formula n) :
    (∀ a, solve n f = some a → Satisfies a f) ∧
    (solve n f = none → ¬ ∃ a, Satisfies a f) := by
  induction n with
  | zero =>
    simp only [solve]
    split
    · rename_i h
      constructor
      · intro a ha
        have he : a = (fun v => Fin.elim0 v) := by funext v; exact Fin.elim0 v
        exact he ▸ h
      · simp
    · rename_i h
      constructor
      · simp
      · intro _ he
        obtain ⟨a,ha⟩ := he
        have eq : a = (fun v => Fin.elim0 v) := by funext v; exact Fin.elim0 v
        exact h (eq ▸ ha)
  | succ n ih =>
    simp only [solve]
    cases he : solve n (canonical (eliminate f)) with
    | none =>
      constructor
      · simp
      · intro _ hh
        obtain ⟨a,ha⟩ := hh
        have ha' : a = extend (a 0) (fun i => a i.succ) := by
          funext v
          exact Fin.cases rfl (fun _ => rfl) v
        rw [ha'] at ha
        exact (ih _).2 he ⟨_,(canonical_sat _ _).mpr (eliminate_complete f _ _ ha)⟩
    | some a =>
      constructor
      · intro b hb
        have hh : extend (pickPivot f a) a = b := Option.some.inj hb
        exact hh ▸ reconstruct f a ((canonical_sat _ _).mp ((ih _).1 a he))
      · simp

theorem solve_complete (n : Nat) (f : Formula n) (h : ∃ a, Satisfies a f) :
    ∃ a, solve n f = some a ∧ Satisfies a f := by
  cases he : solve n f with
  | none => exact False.elim ((solve_spec n f).2 he h)
  | some a => exact ⟨a,rfl,(solve_spec n f).1 a he⟩

end TwoSAT
end SmallDiameterColoring
