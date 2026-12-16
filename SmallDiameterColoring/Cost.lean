import SmallDiameterColoring.Generation

namespace SmallDiameterColoring
namespace Exec

-- Cost units: equality tests on vertex/color pairs and list-cell visits.
-- Fixed scalar overhead is explicitly charged; proof terms cost zero.
-- Generation is charged by emitted/copied list cells, not by CPU time.
def memC {α : Type} [DecidableEq α] (a : α) : List α → Bool × Nat
  | [] => (false,1)
  | b::bs => if a = b then (true,1) else
      let r := memC a bs
      (r.1,1+r.2)

theorem memC_result {α : Type} [DecidableEq α] (a : α) (l : List α) :
    (memC a l).1 = decide (a ∈ l) := by
  induction l with
  | nil => simp [memC]
  | cons b bs ih => simp [memC, List.mem_cons, ih]; split <;> simp_all

theorem memC_bound {α : Type} [DecidableEq α] (a : α) (l : List α) :
    (memC a l).2 ≤ l.length+1 := by
  induction l with
  | nil => simp [memC]
  | cons b bs ih => simp only [memC]; split <;> simp_all <;> omega

theorem forall_colors (p : Color → Prop) :
    (∀ k, p k) ↔ p 0 ∧ p 1 ∧ p 2 := by
  constructor
  · intro h; exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ k
    have hb : k.val < 3 := k.isLt
    have hv : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by
      rcases hv with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hk with rfl | rfl | rfl <;> assumption

def eligibleC {n : Nat} (g : EGraph n) (s : State n) (t : Move n) : Bool × Nat :=
  let a := memC (t.1,(0 : Color)) s
  let b := memC (t.1,(1 : Color)) s
  let c := memC (t.1,(2 : Color)) s
  let e := memC (t.1,t.2.2) g.edges
  let z := memC (t.2.2,t.2.1) s
  ((a.1 == decide ((0 : Color) = t.2.1)) &&
   (b.1 == decide ((1 : Color) = t.2.1)) &&
   (c.1 == decide ((2 : Color) = t.2.1)) && e.1 && z.1,
   20+a.2+b.2+c.2+e.2+z.2)

theorem eligibleC_result {n : Nat} (g : EGraph n) (s : State n) (t : Move n) :
    (eligibleC g s t).1 = decide (Eligible g s t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [eligibleC, memC_result, Bool.and_eq_true, beq_iff_eq,
    decide_eq_decide, decide_eq_true_eq]
  simp only [Eligible, SingletonAt, forall_colors, sem, EGraph.graph]
  simp only [and_assoc]

theorem eligibleC_bound {n : Nat} (g : EGraph n) (s : State n) (t : Move n) :
    (eligibleC g s t).2 + 1 ≤ 4*s.length + g.edges.length + 26 := by
  have h0 := memC_bound (t.1,(0 : Color)) s
  have h1 := memC_bound (t.1,(1 : Color)) s
  have h2 := memC_bound (t.1,(2 : Color)) s
  have he := memC_bound (t.1,t.2.2) g.edges
  have hz := memC_bound (t.2.2,t.2.1) s
  simp only [eligibleC]
  omega

def findC {n : Nat} (g : EGraph n) (s : State n) : List (Move n) → Option (Move n) × Nat
  | [] => (none,1)
  | t::ts =>
    let test := eligibleC g s t
    if test.1 then (some t,test.2+1) else
      let r := findC g s ts
      (r.1,test.2+1+r.2)

theorem findC_result {n : Nat} (g : EGraph n) (s : State n) (ts : List (Move n)) :
    (findC g s ts).1 = ts.find? (fun t => decide (Eligible g s t)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases ht : Eligible g s t <;>
      simp [findC, eligibleC_result, List.find?_cons, ih, ht]

theorem findC_bound {n : Nat} (g : EGraph n) (s : State n) (ts : List (Move n)) :
    (findC g s ts).2 ≤ ts.length*(4*s.length+g.edges.length+26)+1 := by
  induction ts with
  | nil => simp [findC]
  | cons t ts ih =>
    have hb := eligibleC_bound g s t
    simp only [findC]
    split <;> simp only [List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

def eraseC {n : Nat} (v : Fin n) (c : Color) : State n → State n × Nat
  | [] => ([],1)
  | p::ps =>
    let r := eraseC v c ps
    (if p = (v,c) then r.1 else p::r.1, r.2+1)

theorem eraseC_spec {n : Nat} (s : State n) (v : Fin n) (c : Color) :
    (eraseC v c s).1 = erase s v c ∧ (eraseC v c s).2 = s.length+1 := by
  induction s with
  | nil => simp [eraseC, erase]
  | cons p ps ih => simp [eraseC, erase, List.filter_cons, ih.1, ih.2]

def generation (n : Nat) : Nat := 10*(3*n*n+3*n+n+1)

def roundBudget (n m e : Nat) : Nat := generation n + (3*n*n)*(4*m+e+26)+m+3

theorem roundBudget_mono (n m m' e e' : Nat) (hm : m' ≤ m) (he : e' ≤ e) :
    roundBudget n m' e' ≤ roundBudget n m e := by
  have ha : 4*m'+e'+26 ≤ 4*m+e+26 := by omega
  have hb := Nat.mul_le_mul_left (3*n*n) ha
  unfold roundBudget
  omega

-- Instrumented implementation, returning exactly the same saturated state.
def saturateC {n : Nat} (g : EGraph n) (s : State n) : State n × Nat :=
  let q := findC g s (movesC n).1
  match h : q.1 with
  | none => (s,(movesC n).2+q.2)
  | some t =>
    let d := eraseC t.2.2 t.2.1 s
    let r := saturateC g d.1
    (r.1,(movesC n).2+q.2+d.2+1+r.2)
termination_by s.length
decreasing_by
  rw [(eraseC_spec _ _ _).1]
  apply erase_decreases
  apply (pick_some g s t _).2.2
  change (findC g s (movesC n).1).1 = some t at h
  simpa [pick, findC_result, movesC_result] using h

theorem saturateC_result {n : Nat} (g : EGraph n) (s : State n) :
    (saturateC g s).1 = saturate g s := by
  rw [saturateC, saturate]
  dsimp only
  unfold pick
  split <;> split
  · rfl
  · rename_i h1 t h2
    rw [findC_result, movesC_result] at h1
    rw [h1] at h2
    contradiction
  · rename_i t h1 h2
    rw [findC_result, movesC_result] at h1
    rw [h1] at h2
    contradiction
  · rename_i t h1 t' h2
    have ht := pick_some g s t (by simpa [pick, findC_result, movesC_result] using h1)
    rw [findC_result, movesC_result] at h1
    have he : t = t' := Option.some.inj (h1.symm.trans h2)
    subst t'
    rw [(eraseC_spec _ _ _).1, saturateC_result]
termination_by s.length
decreasing_by
  exact erase_decreases _ _ _ ht.2.2

theorem saturateC_bound {n : Nat} (g : EGraph n) (s : State n) :
    (saturateC g s).2 ≤ (s.length+1)*roundBudget n s.length g.edges.length := by
  rw [saturateC]
  have hg : (movesC n).2 ≤ generation n := movesC_bound n
  have hf := findC_bound g s (moves n)
  rw [moves_length] at hf
  split
  · dsimp only
    rw [movesC_result]
    have hbase : (movesC n).2 + (findC g s (moves n)).2 ≤ roundBudget n s.length g.edges.length := by
      unfold roundBudget; omega
    have hmul := Nat.mul_le_mul_right (roundBudget n s.length g.edges.length)
      (show 1 ≤ s.length+1 by omega)
    exact Nat.le_trans hbase (by simpa using hmul)
  · rename_i t h
    have ht : Eligible g s t := pick_some _ _ _ (by simpa [pick, findC_result, movesC_result] using h)
    have hd := erase_decreases s t.2.2 t.2.1 ht.2.2
    have hds := eraseC_spec s t.2.2 t.2.1
    have ih := saturateC_bound g (eraseC t.2.2 t.2.1 s).1
    rw [hds.1] at ih
    have hrec : (saturateC g (erase s t.2.2 t.2.1)).2 ≤
        s.length * roundBudget n s.length g.edges.length :=
      Nat.le_trans ih (Nat.mul_le_mul (by omega)
        (roundBudget_mono _ _ _ _ _ (by omega) (Nat.le_refl _)))
    dsimp only
    rw [hds.1, hds.2, movesC_result]
    have hround : (movesC n).2+(findC g s (moves n)).2+(s.length+1)+1 ≤
        roundBudget n s.length g.edges.length := by unfold roundBudget; omega
    have hh := Nat.add_le_add hround hrec
    simpa [Nat.add_mul, Nat.add_comm, Nat.one_mul] using hh
termination_by s.length
decreasing_by
  rw [(eraseC_spec _ _ _).1]
  exact erase_decreases _ _ _ ht.2.2

def polynomial (n : Nat) : Nat := (3*n+1)*roundBudget n (3*n) (n*n)

theorem polynomial_bound {n : Nat} (g : EGraph n) (s : State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    (saturateC g s).2 ≤ polynomial n := by
  exact Nat.le_trans (saturateC_bound g s)
    (Nat.mul_le_mul (by omega) (roundBudget_mono _ _ _ _ _ hs he))

def emptyAtC {n : Nat} (s : State n) (v : Fin n) : Bool × Nat :=
  let a := memC (v,(0 : Color)) s
  let b := memC (v,(1 : Color)) s
  let c := memC (v,(2 : Color)) s
  (!a.1 && !b.1 && !c.1,10+a.2+b.2+c.2)

theorem emptyAtC_result {n : Nat} (s : State n) (v : Fin n) :
    (emptyAtC s v).1 = decide (∀ c : Color, ¬ sem s v c) := by
  apply Bool.eq_iff_iff.mpr
  simp [emptyAtC, memC_result, forall_colors, sem, and_assoc]

theorem emptyAtC_bound {n : Nat} (s : State n) (v : Fin n) :
    (emptyAtC s v).2+1 ≤ 3*s.length+14 := by
  have h0 := memC_bound (v,(0 : Color)) s
  have h1 := memC_bound (v,(1 : Color)) s
  have h2 := memC_bound (v,(2 : Color)) s
  simp only [emptyAtC]
  omega

def emptyScanC {n : Nat} (s : State n) : List (Fin n) → Bool × Nat
  | [] => (false,1)
  | v::vs =>
    let t := emptyAtC s v
    if t.1 then (true,t.2+1) else
      let r := emptyScanC s vs
      (r.1,t.2+1+r.2)

theorem emptyScanC_result {n : Nat} (s : State n) (vs : List (Fin n)) :
    (emptyScanC s vs).1 = vs.any (fun v => decide (∀ c : Color, ¬ sem s v c)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [emptyScanC]
    split
    · rename_i h
      simp [List.any_cons, ← emptyAtC_result, h]
    · rename_i h
      simp [List.any_cons, ← emptyAtC_result, h, ih]

theorem emptyScanC_bound {n : Nat} (s : State n) (vs : List (Fin n)) :
    (emptyScanC s vs).2 ≤ vs.length*(3*s.length+14)+1 := by
  induction vs with
  | nil => simp [emptyScanC]
  | cons v vs ih =>
    have hv := emptyAtC_bound s v
    simp only [emptyScanC]
    split <;> simp only [List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

def normalizeC {n : Nat} (g : EGraph n) (s : State n) : Option (State n) × Nat :=
  let r := saturateC g s
  let vs := ofFnC (fun v : Fin n => v)
  let e := emptyScanC r.1 vs.1
  (if e.1 then none else some r.1,r.2+e.2+vs.2)

theorem normalizeC_spec {n : Nat} (g : EGraph n) (s : State n) :
    (match (normalizeC g s).1 with
    | none => ¬ ∃ f, Valid g.graph (sem s) f
    | some t => Saturated g t ∧ reject t = false ∧
        Restricts (sem t) (sem s) ∧
        ∀ f, Valid g.graph (sem t) f ↔ Valid g.graph (sem s) f) := by
  simp only [normalizeC, (ofFnC_spec _).1, saturateC_result, emptyScanC_result]
  change (match (if reject (saturate g s) then none else some (saturate g s)) with
    | none => _
    | some t => _)
  cases he : reject (saturate g s) with
  | false => exact ⟨(saturate_spec g s).1,he,(saturate_spec g s).2.1,
      (saturate_spec g s).2.2.2⟩
  | true =>
    intro hf
    obtain ⟨f,hv⟩ := hf
    exact reject_sound g _ he ⟨f,((saturate_spec g s).2.2.2 f).mpr hv⟩

def totalPolynomial (n : Nat) : Nat := polynomial n + n*(9*n+14)+n+2

theorem normalizeC_bound {n : Nat} (g : EGraph n) (s : State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    (normalizeC g s).2 ≤ totalPolynomial n := by
  have hp := polynomial_bound g s hs he
  have hs' : (saturateC g s).1.length ≤ 3*n := by
    rw [saturateC_result]
    exact Nat.le_trans (saturate_spec g s).2.2.1 hs
  have hb := emptyScanC_bound (saturateC g s).1 (List.finRange n)
  rw [List.length_finRange] at hb
  have hc := Nat.mul_le_mul_left n (show 3*(saturateC g s).1.length+14 ≤ 9*n+14 by omega)
  have hh : (emptyScanC (saturateC g s).1 (List.finRange n)).2 ≤ n*(9*n+14)+1 := by omega
  simp only [normalizeC, totalPolynomial, (ofFnC_spec _).1, (ofFnC_spec _).2]
  change (saturateC g s).2 + (emptyScanC (saturateC g s).1 (List.finRange n)).2 +
    (n+1) ≤ polynomial n+n*(9*n+14)+n+2
  omega

theorem totalPolynomial_expansion (n : Nat) :
    totalPolynomial n = 9*(n*n*n*n*n)+111*(n*n*n*n)+360*(n*n*n)+
      246*(n*n)+97*n+15 := by
  simp only [totalPolynomial, polynomial, roundBudget, generation,
    Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  simp only [Nat.reduceMul, Nat.one_mul, Nat.mul_one]
  simp only [← Nat.mul_assoc]
  omega

end Exec
end SmallDiameterColoring
