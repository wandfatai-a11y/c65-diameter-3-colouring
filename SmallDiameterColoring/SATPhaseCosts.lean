import SmallDiameterColoring.CompositionalCosts
import SmallDiameterColoring.SATNormalizationCost
import SmallDiameterColoring.ResolutionCosts

namespace SmallDiameterColoring
namespace TwoSAT

def lowerC {n : Nat} : Atom (n+1) → Costed.Run (Role n)
  | .constant b => (.rest (.constant b),2)
  | .literal v b => (Fin.cases (.pivot b) (fun w => .rest (.literal w b)) v,3)

theorem lowerC_spec {n : Nat} (t : Atom (n+1)) :
    (lowerC t).1 = lower t ∧ (lowerC t).2 ≤ 3 := by cases t <;> simp [lowerC,lower]

def splitClauseC {n : Nat} (cl : Clause (n+1)) : Costed.Run (Piece n) :=
  let a := lowerC cl.1
  let b := lowerC cl.2
  (match a.1,b.1 with
    | .rest p,.rest q => .base (p,q)
    | .pivot true,.rest q | .rest q,.pivot true => .positive q
    | .pivot false,.rest q | .rest q,.pivot false => .negative q
    | .pivot true,.pivot true => .positive (.constant false)
    | .pivot false,.pivot false => .negative (.constant false)
    | _,_ => .taut,a.2+b.2+4)

theorem splitClauseC_spec {n : Nat} (cl : Clause (n+1)) :
    (splitClauseC cl).1 = splitClause cl ∧ (splitClauseC cl).2 ≤ 10 := by
  have ha := lowerC_spec cl.1
  have hb := lowerC_spec cl.2
  constructor
  · simp only [splitClauseC,ha.1,hb.1]
    rfl
  · simp only [splitClauseC]
    omega

def basesC {n : Nat} (f : Formula (n+1)) : Costed.Run (Formula n) :=
  Costed.filterMapM (fun cl => let p := splitClauseC cl;
    (match p.1 with | .base b => some b | _ => none,p.2+1)) f

def positivesC {n : Nat} (f : Formula (n+1)) : Costed.Run (List (Atom n)) :=
  Costed.filterMapM (fun cl => let p := splitClauseC cl;
    (match p.1 with | .positive b => some b | _ => none,p.2+1)) f

def negativesC {n : Nat} (f : Formula (n+1)) : Costed.Run (List (Atom n)) :=
  Costed.filterMapM (fun cl => let p := splitClauseC cl;
    (match p.1 with | .negative b => some b | _ => none,p.2+1)) f

theorem basesC_spec {n : Nat} (f : Formula (n+1)) :
    (basesC f).1 = bases f ∧ (basesC f).2 ≤ 14*f.length+1 := by
  constructor
  · simp only [basesC,Costed.filterMapM_value,(splitClauseC_spec _).1]
    rfl
  · unfold basesC
    rw [Nat.mul_comm 14 f.length]
    apply Costed.filterMapM_bound _ f 11
    intro cl hc
    change (splitClauseC cl).2+1 ≤ 11
    have hh := (splitClauseC_spec cl).2
    omega

theorem positivesC_spec {n : Nat} (f : Formula (n+1)) :
    (positivesC f).1 = positives f ∧ (positivesC f).2 ≤ 14*f.length+1 := by
  constructor
  · simp only [positivesC,Costed.filterMapM_value,(splitClauseC_spec _).1]
    rfl
  · unfold positivesC
    rw [Nat.mul_comm 14 f.length]
    apply Costed.filterMapM_bound _ f 11
    intro cl hc
    change (splitClauseC cl).2+1 ≤ 11
    have hh := (splitClauseC_spec cl).2
    omega

theorem negativesC_spec {n : Nat} (f : Formula (n+1)) :
    (negativesC f).1 = negatives f ∧ (negativesC f).2 ≤ 14*f.length+1 := by
  constructor
  · simp only [negativesC,Costed.filterMapM_value,(splitClauseC_spec _).1]
    rfl
  · unfold negativesC
    rw [Nat.mul_comm 14 f.length]
    apply Costed.filterMapM_bound _ f 11
    intro cl hc
    change (splitClauseC cl).2+1 ≤ 11
    have hh := (splitClauseC_spec cl).2
    omega

-- Hoists the negative partition outside the Cartesian product. Equality with
-- eliminate is proved below; the original algorithm remains unchanged.
def eliminateC {n : Nat} (f : Formula (n+1)) : Costed.Run (Formula n) :=
  let bs := basesC f
  let ps := positivesC f
  let qs := negativesC f
  let cross := Costed.flatMapM (fun p => Costed.mapM (fun q => Costed.ret (p,q)) qs.1) ps.1
  let result := Exec.appendC bs.1 cross.1
  (result.1,bs.2+ps.2+qs.2+cross.2+result.2+6)

theorem eliminateC_value {n : Nat} (f : Formula (n+1)) : (eliminateC f).1 = eliminate f := by
  simp only [eliminateC,(Exec.appendC_spec _ _).1,Costed.flatMapM_value,Costed.mapM_value,
    (basesC_spec _).1,(positivesC_spec _).1,(negativesC_spec _).1,Costed.ret]
  rfl

theorem eliminateC_bound {n : Nat} (f : Formula (n+1)) :
    (eliminateC f).2 ≤ 100*(f.length+1)^2 := by
  have hb := basesC_spec f
  have hp := positivesC_spec f
  have hq := negativesC_spec f
  have hl := parts_length f
  have hcross := Costed.flatMapM_bound
    (fun p => Costed.mapM (fun q => Costed.ret (p,q)) (negativesC f).1)
    (positivesC f).1 (4*f.length+1) f.length (by
      intro p hpm
      have hx := Costed.mapM_bound (fun q => Costed.ret (p,q)) (negativesC f).1 1
        (by intro q hqm; exact Nat.le_refl _)
      rw [hq.1] at hx
      have hh := Nat.mul_le_mul_right 4 hl.2.2
      refine ⟨?_,?_⟩
      · rw [hq.1]
        exact Nat.le_trans hx (by omega)
      · simp only [Costed.mapM_value,Costed.ret,List.length_map,hq.1]
        exact hl.2.2)
  rw [hp.1] at hcross
  have hmul := Nat.mul_le_mul_right (5*f.length+4) hl.2.1
  have hcross' : (Costed.flatMapM (fun p => Costed.mapM (fun q => Costed.ret (p,q)) (negativesC f).1)
      (positivesC f).1).2 ≤ f.length*(5*f.length+4)+1 := by
    rw [hp.1]
    have he : 4*f.length+1+f.length+3 = 5*f.length+4 := by omega
    rw [he] at hcross
    omega
  simp only [eliminateC,(Exec.appendC_spec _ _).2,hb.1]
  nlinarith

abbrev AssignmentC (n : Nat) := Fin n → Costed.Run Bool
def eraseAssignment {n : Nat} (a : AssignmentC n) : Assignment n := fun v => (a v).1

def extendC {n : Nat} (b : Bool) (a : AssignmentC n) : AssignmentC (n+1) :=
  Fin.cases (b,1) (fun v => let q := a v; (q.1,q.2+1))

theorem extendC_value {n : Nat} (b : Bool) (a : AssignmentC n) :
    eraseAssignment (extendC b a) = extend b (eraseAssignment a) := by
  funext v
  exact Fin.cases rfl (fun _ => rfl) v

theorem extendC_bound {n : Nat} (b : Bool) (a : AssignmentC n) (Q : Nat)
    (ha : ∀ v, (a v).2 ≤ Q) (v : Fin (n+1)) : (extendC b a v).2 ≤ Q+1 := by
  refine Fin.cases (by simp [extendC]) (fun w => ?_) v
  simp only [extendC,Fin.cases_succ]
  exact Nat.add_le_add_right (ha w) 1

def evalC {n : Nat} (a : AssignmentC n) : Atom n → Costed.Run Bool
  | .constant b => (b,1)
  | .literal v b => let q := a v; (q.1 == b,q.2+2)

theorem evalC_spec {n : Nat} (a : AssignmentC n) (t : Atom n) :
    (evalC a t).1 = true ↔ Eval (eraseAssignment a) t := by
  cases t <;> simp [evalC,Eval,eraseAssignment]

theorem evalC_bound {n : Nat} (a : AssignmentC n) (Q : Nat) (ha : ∀ v, (a v).2 ≤ Q) (t : Atom n) :
    (evalC a t).2 ≤ Q+2 := by cases t <;> simp [evalC]; exact ha _

def clauseC {n : Nat} (a : AssignmentC n) (cl : Clause n) : Costed.Run Bool :=
  let p := evalC a cl.1
  let q := evalC a cl.2
  (p.1 || q.1,p.2+q.2+1)

theorem clauseC_spec {n : Nat} (a : AssignmentC n) (cl : Clause n) :
    (clauseC a cl).1 = true ↔ ClauseSat (eraseAssignment a) cl := by
  simp only [clauseC,Bool.or_eq_true,evalC_spec,ClauseSat]

def satisfiesC {n : Nat} (a : AssignmentC n) (f : Formula n) : Costed.Run Bool := Costed.allM (clauseC a) f

theorem satisfiesC_spec {n : Nat} (a : AssignmentC n) (f : Formula n) :
    (satisfiesC a f).1 = true ↔ Satisfies (eraseAssignment a) f := by
  simp only [satisfiesC,Costed.allM_value,List.all_eq_true,clauseC_spec,Satisfies]

theorem satisfiesC_bound {n : Nat} (a : AssignmentC n) (Q : Nat) (ha : ∀ v, (a v).2 ≤ Q) (f : Formula n) :
    (satisfiesC a f).2 ≤ f.length*(2*Q+7)+1 := by
  apply Costed.allM_bound _ f (2*Q+5)
  intro cl hc
  have h1 := evalC_bound a Q ha cl.1
  have h2 := evalC_bound a Q ha cl.2
  simp only [clauseC]
  omega

def pickPivotC {n : Nat} (f : Formula (n+1)) (a : AssignmentC n) : Costed.Run Bool :=
  let ps := positivesC f
  let check := Costed.allM (evalC a) ps.1
  (!check.1,ps.2+check.2+2)

theorem pickPivotC_value {n : Nat} (f : Formula (n+1)) (a : AssignmentC n) :
    (pickPivotC f a).1 = pickPivot f (eraseAssignment a) := by
  have ht : (Costed.allM (evalC a) (positivesC f).1).1 = true ↔ AllAtoms (eraseAssignment a) (positives f) := by
    simp only [Costed.allM_value,List.all_eq_true,evalC_spec,(positivesC_spec _).1,AllAtoms]
  unfold pickPivotC pickPivot
  cases he : (Costed.allM (evalC a) (positivesC f).1).1 <;> simp_all

theorem pickPivotC_bound {n : Nat} (f : Formula (n+1)) (a : AssignmentC n) (Q : Nat)
    (ha : ∀ v, (a v).2 ≤ Q) : (pickPivotC f a).2 ≤ f.length*(Q+20)+10 := by
  have hp := positivesC_spec f
  have hpart := (parts_length f).2.1
  have ht := Costed.allM_bound (evalC a) (positivesC f).1 (Q+2)
    (by intro t ht; exact evalC_bound a Q ha t)
  rw [hp.1] at ht
  have hmul := Nat.mul_le_mul_right (Q+4) hpart
  simp only [pickPivotC,hp.1]
  nlinarith

end TwoSAT
end SmallDiameterColoring
