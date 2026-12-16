import SmallDiameterColoring.Executable

namespace SmallDiameterColoring
namespace Exec

-- The range generator uses the same fold as List.ofFn, with a cell counter.
def ofFnC {α : Type} {n : Nat} (f : Fin n → α) : List α × Nat :=
  Fin.foldr n (fun i r => (f i::r.1,r.2+1)) ([],1)

theorem ofFnC_spec {α : Type} {n : Nat} (f : Fin n → α) :
    (ofFnC f).1 = List.ofFn f ∧ (ofFnC f).2 = n+1 := by
  induction n with
  | zero => simp [ofFnC, List.ofFn, Fin.foldr_zero]
  | succ n ih =>
    have h := ih (fun i => f i.succ)
    simpa [ofFnC, List.ofFn, Fin.foldr_succ] using
      (show f 0 :: (ofFnC (fun i => f i.succ)).1 = f 0 :: List.ofFn (fun i => f i.succ) ∧
        (ofFnC (fun i => f i.succ)).2+1 = n+1+1 from ⟨congrArg (List.cons (f 0)) h.1,by omega⟩)

def mapC {α β : Type} (f : α → β) : List α → List β × Nat
  | [] => ([],1)
  | a::as => let r := mapC f as; (f a::r.1,r.2+1)

theorem mapC_spec {α β : Type} (f : α → β) (l : List α) :
    (mapC f l).1 = l.map f ∧ (mapC f l).2 = l.length+1 := by
  induction l with
  | nil => simp [mapC]
  | cons a as ih => simp [mapC, ih.1,ih.2]

def appendC {α : Type} : List α → List α → List α × Nat
  | [],ys => (ys,1)
  | x::xs,ys => let r := appendC xs ys; (x::r.1,r.2+1)

theorem appendC_spec {α : Type} (xs ys : List α) :
    (appendC xs ys).1 = xs++ys ∧ (appendC xs ys).2 = xs.length+1 := by
  induction xs with
  | nil => simp [appendC]
  | cons x xs ih => simp [appendC, ih.1,ih.2]

def flatC {α β : Type} (f : α → List β × Nat) : List α → List β × Nat
  | [] => ([],1)
  | a::as =>
    let x := f a
    let y := flatC f as
    let z := appendC x.1 y.1
    (z.1,x.2+y.2+z.2+1)

theorem flatC_result {α β : Type} (f : α → List β × Nat) (l : List α) :
    (flatC f l).1 = l.flatMap (fun a => (f a).1) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [flatC, (appendC_spec _ _).1, ih]

theorem flatC_bound {α β : Type} (f : α → List β × Nat) (l : List α) (j k : Nat)
    (hf : ∀ a ∈ l, (f a).2 ≤ j ∧ (f a).1.length ≤ k) :
    (flatC f l).2 ≤ l.length*(j+k+2)+1 := by
  induction l with
  | nil => simp [flatC]
  | cons a as ih =>
    have ha := hf a (by simp)
    have hi := ih (by intro b hb; exact hf b (by simp [hb]))
    simp only [flatC, (appendC_spec _ _).2, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def atomsC (n : Nat) : State n × Nat :=
  let vs := ofFnC (fun v : Fin n => v)
  let cs := ofFnC (fun c : Color => c)
  let r := flatC (fun v => mapC (fun c => (v,c)) cs.1) vs.1
  (r.1,vs.2+cs.2+r.2+1)

theorem atomsC_result (n : Nat) : (atomsC n).1 = atoms n := by
  simp only [atomsC, (ofFnC_spec _).1, flatC_result, (mapC_spec _ _).1]
  rfl

theorem atomsC_bound (n : Nat) : (atomsC n).2 ≤ 10*n+7 := by
  have hf := flatC_bound
    (fun v : Fin n => mapC (fun c => (v,c)) (ofFnC (fun c : Color => c)).1)
    (ofFnC (fun v : Fin n => v)).1 4 3 (by
      intro v hv
      simp [(mapC_spec _ _).2,(mapC_spec _ _).1,(ofFnC_spec _).1])
  simp only [(ofFnC_spec _).1, List.length_ofFn] at hf
  simp only [atomsC, (ofFnC_spec _).2]
  simp only [(ofFnC_spec _).1]
  omega

def movesC (n : Nat) : List (Move n) × Nat :=
  let ps := atomsC n
  let vs := ofFnC (fun v : Fin n => v)
  let r := flatC (fun p => mapC (fun v => (p.1,p.2,v)) vs.1) ps.1
  (r.1,ps.2+vs.2+r.2+1)

theorem movesC_result (n : Nat) : (movesC n).1 = moves n := by
  simp only [movesC, atomsC_result, (ofFnC_spec _).1, flatC_result, (mapC_spec _ _).1]
  rfl

theorem movesC_bound (n : Nat) : (movesC n).2 ≤ 10*(3*n*n+3*n+n+1) := by
  have ha := atomsC_bound n
  have hf := flatC_bound
    (fun p : Fin n × Color => mapC (fun v => (p.1,p.2,v)) (ofFnC (fun v : Fin n => v)).1)
    (atomsC n).1 (n+1) n (by
      intro p hp
      simp [(mapC_spec _ _).2,(mapC_spec _ _).1,(ofFnC_spec _).1])
  rw [atomsC_result, atoms_length] at hf
  simp only [movesC, (ofFnC_spec _).2]
  simp only [atomsC_result]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at hf ⊢
  omega

end Exec
end SmallDiameterColoring
