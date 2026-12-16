import SmallDiameterColoring.AssignmentClosure13

namespace SmallDiameterColoring.TwoSAT

-- Direct interpretation of the finite environment. It neither materializes
-- cells nor accepts an AssignmentC function as an argument.
def AssignmentData.queryDataC : {n : Nat} → AssignmentData n → Fin n → Costed.Run Bool
  | 0,.nil,v => Fin.elim0 v
  | _+1,.cons b tail,v =>
    Fin.cases (b,1) (fun u => let q := tail.queryDataC u; (q.1,q.2+1)) v

theorem AssignmentData.queryDataC_exact {n : Nat} (a : AssignmentData n) (v : Fin n) :
    a.queryDataC v=a.query v := by
  induction a with
  | nil => exact Fin.elim0 v
  | cons b a ih =>
    refine Fin.cases rfl (fun u => ?_) v
    simpa only [queryDataC,query,extendC,Fin.cases_succ] using
      congrArg (fun q : Costed.Run Bool => (q.1,q.2+1)) (ih u)

def evalDataC {n : Nat} (a : AssignmentData n) : Atom n → Costed.Run Bool
  | .constant b => (b,1)
  | .literal v b => let q := a.queryDataC v; (q.1 == b,q.2+2)

theorem evalDataC_exact {n : Nat} (a : AssignmentData n) (t : Atom n) :
    evalDataC a t=evalC a.query t := by
  cases t <;> simp only [evalDataC,evalC,AssignmentData.queryDataC_exact]

def clauseDataC {n : Nat} (a : AssignmentData n) (cl : Clause n) : Costed.Run Bool :=
  let p := evalDataC a cl.1
  let q := evalDataC a cl.2
  (p.1 || q.1,p.2+q.2+1)

theorem clauseDataC_exact {n : Nat} (a : AssignmentData n) (cl : Clause n) :
    clauseDataC a cl=clauseC a.query cl := by
  simp only [clauseDataC,clauseC,evalDataC_exact]

-- Closed first-order scans: the only environment is explicit data a.
def satisfiesDataC {n : Nat} (a : AssignmentData n) : Formula n → Costed.Run Bool
  | [] => (true,1)
  | cl::rest =>
    let first := clauseDataC a cl
    if first.1 then let tail := satisfiesDataC a rest; (tail.1,first.2+tail.2+2)
    else (false,first.2+2)

theorem satisfiesDataC_exact {n : Nat} (a : AssignmentData n) (f : Formula n) :
    satisfiesDataC a f=satisfiesC a.query f := by
  induction f with
  | nil => rfl
  | cons cl rest ih =>
    simp only [satisfiesDataC,satisfiesC,Costed.allM,clauseDataC_exact] at ih ⊢
    rw [ih]

def atomsDataC {n : Nat} (a : AssignmentData n) : List (Atom n) → Costed.Run Bool
  | [] => (true,1)
  | atom::rest =>
    let first := evalDataC a atom
    if first.1 then let tail := atomsDataC a rest; (tail.1,first.2+tail.2+2)
    else (false,first.2+2)

theorem atomsDataC_exact {n : Nat} (a : AssignmentData n) (atoms : List (Atom n)) :
    atomsDataC a atoms=Costed.allM (evalC a.query) atoms := by
  induction atoms with
  | nil => rfl
  | cons atom rest ih => simp only [atomsDataC,Costed.allM,evalDataC_exact,ih]

def pickPivotDataC {n : Nat} (f : Formula (n+1)) (a : AssignmentData n) : Costed.Run Bool :=
  let ps := positivesC f
  let check := atomsDataC a ps.1
  (!check.1,ps.2+check.2+2)

theorem pickPivotDataC_exact {n : Nat} (f : Formula (n+1)) (a : AssignmentData n) :
    pickPivotDataC f a=pickPivotC f a.query := by
  simp only [pickPivotDataC,pickPivotC,atomsDataC_exact]

-- Only the assignment decisions have been defunctionalized here. Formula
-- elimination/canonicalization remain the preserved concrete source routines.
def solveFirstOrderC : (n : Nat) → Formula n → Costed.Run (Option (AssignmentData n))
  | 0,f =>
    let test := satisfiesDataC AssignmentData.nil f
    (if test.1 then some .nil else none,test.2+2)
  | n+1,f =>
    let e := eliminateC f
    let c := canonicalC e.1
    let child := solveFirstOrderC n c.1
    match child.1 with
    | none => (none,e.2+c.2+child.2+3)
    | some a =>
      let pivot := pickPivotDataC f a
      (some (.cons pivot.1 a),e.2+c.2+child.2+pivot.2+5)

theorem solveFirstOrderC_exact (n : Nat) (f : Formula n) :
    solveFirstOrderC n f=solveDataC n f := by
  induction n with
  | zero => simp only [solveFirstOrderC,solveDataC,satisfiesDataC_exact]
  | succ n ih =>
    simp only [solveFirstOrderC,solveDataC,ih,pickPivotDataC_exact]
    rfl

theorem solveFirstOrderC_value (n : Nat) (f : Formula n) :
    (solveFirstOrderC n f).1.map (fun a => eraseAssignment a.query)=solve n f := by
  rw [solveFirstOrderC_exact]
  exact solveDataC_value n f

theorem solveFirstOrderC_cost (n : Nat) (f : Formula n) :
    (solveFirstOrderC n f).2=(solveFullC n f).2 := by
  rw [solveFirstOrderC_exact]
  exact solveDataC_cost n f

theorem solveFirstOrderC_polynomial (n : Nat) (f : Formula n) (hf : f.length≤widthBound n) :
    (solveFirstOrderC n f).2≤(n+1)*fullStage n (widthBound n) := by
  rw [solveFirstOrderC_exact]
  exact solveDataC_polynomial n f hf

end SmallDiameterColoring.TwoSAT
