import SmallDiameterColoring.SATTerminalCost

namespace SmallDiameterColoring.TwoSAT

-- Finite, first-order environments for the exact extendC closure chain.
-- No constructor contains a function or an arbitrary callback.
inductive AssignmentData : Nat → Type where
  | nil : AssignmentData 0
  | cons {n : Nat} (head : Bool) (tail : AssignmentData n) : AssignmentData (n+1)
  deriving Repr

def AssignmentData.cells : {n : Nat} → AssignmentData n → List Bool
  | 0,.nil => []
  | _+1,.cons b tail => b::tail.cells

theorem AssignmentData.cells_length {n : Nat} (a : AssignmentData n) : a.cells.length=n := by
  induction a with
  | nil => rfl
  | cons b a ih => simpa [cells] using congrArg Nat.succ ih

def AssignmentData.query : {n : Nat} → AssignmentData n → AssignmentC n
  | 0,.nil => fun v => Fin.elim0 v
  | _+1,.cons b tail => extendC b tail.query

theorem AssignmentData.query_cost {n : Nat} (a : AssignmentData n) (v : Fin n) :
    (a.query v).2=v.val+1 := by
  induction a with
  | nil => exact Fin.elim0 v
  | cons b a ih =>
    refine Fin.cases ?_ (fun u => ?_) v
    · rfl
    · simpa [query,extendC] using ih u

-- A first-order cursor interpreter. Each step examines exactly one list cell;
-- its counter is the number of cells examined, including the selected cell.
def assignmentCursor : List Bool → Nat → Option Bool × Nat
  | [],_ => (none,1)
  | b::_,0 => (some b,1)
  | _::tail,k+1 => let q := assignmentCursor tail k; (q.1,q.2+1)

-- This is an operational relation: constructors are actual cursor actions,
-- rather than an arbitrary source function accepted at cost one.
inductive AssignmentCursorSteps : List Bool → Nat → Bool → Nat → Prop where
  | here (b : Bool) (tail : List Bool) : AssignmentCursorSteps (b::tail) 0 b 1
  | next {tail : List Bool} {k t : Nat} {b : Bool} (head : Bool)
      (run : AssignmentCursorSteps tail k b t) :
      AssignmentCursorSteps (head::tail) (k+1) b (t+1)

theorem assignmentCursor_steps_sound {cells : List Bool} {k t : Nat} {b : Bool}
    (h : AssignmentCursorSteps cells k b t) : assignmentCursor cells k=(some b,t) := by
  induction h with
  | here b tail => rfl
  | next head h ih => simp only [assignmentCursor,ih]

theorem AssignmentData.cursor_steps {n : Nat} (a : AssignmentData n) (v : Fin n) :
    AssignmentCursorSteps a.cells v.val (a.query v).1 (a.query v).2 := by
  induction a with
  | nil => exact Fin.elim0 v
  | cons b a ih =>
    refine Fin.cases ?_ (fun u => ?_) v
    · exact AssignmentCursorSteps.here b a.cells
    · exact AssignmentCursorSteps.next b (ih u)

theorem AssignmentData.cursor_query {n : Nat} (a : AssignmentData n) (v : Fin n) :
    assignmentCursor a.cells v.val=(some (a.query v).1,(a.query v).2) :=
  assignmentCursor_steps_sound (a.cursor_steps v)

theorem AssignmentCursorSteps.exact_time {cells : List Bool} {k t : Nat} {b : Bool}
    (h : AssignmentCursorSteps cells k b t) : t=k+1 := by
  induction h with
  | here => rfl
  | next head h ih => omega

-- The concrete terminal solver with a data result instead of a function result.
-- Existing formula operations and their counters are preserved exactly.
def solveDataC : (n : Nat) → Formula n → Costed.Run (Option (AssignmentData n))
  | 0,f =>
    let test := satisfiesC AssignmentData.nil.query f
    (if test.1 then some .nil else none,test.2+2)
  | n+1,f =>
    let e := eliminateC f
    let c := canonicalC e.1
    let child := solveDataC n c.1
    match child.1 with
    | none => (none,e.2+c.2+child.2+3)
    | some a =>
      let pivot := pickPivotC f a.query
      (some (.cons pivot.1 a),e.2+c.2+child.2+pivot.2+5)

theorem solveDataC_exact (n : Nat) (f : Formula n) :
    ((solveDataC n f).1.map AssignmentData.query,(solveDataC n f).2)=solveFullC n f := by
  induction n with
  | zero =>
    simp only [solveDataC,solveFullC,AssignmentData.query]
    split <;> rfl
  | succ n ih =>
    have h := ih (canonicalC (eliminateC f).1).1
    dsimp only [solveDataC,solveFullC]
    rw [←h]
    cases hc : (solveDataC n (canonicalC (eliminateC f).1).1).1 with
    | none => simp only [hc,Option.map_none]; rfl
    | some a => simp only [hc,Option.map_some,AssignmentData.query]; rfl

theorem solveDataC_value (n : Nat) (f : Formula n) :
    (solveDataC n f).1.map (fun a => eraseAssignment a.query)=solve n f := by
  have h := congrArg Prod.fst (solveDataC_exact n f)
  have hv := solveFullC_value n f
  rw [←h] at hv
  simpa only [Option.map_map,Function.comp_def] using hv

theorem solveDataC_cost (n : Nat) (f : Formula n) :
    (solveDataC n f).2=(solveFullC n f).2 :=
  congrArg Prod.snd (solveDataC_exact n f)

theorem solveDataC_polynomial (n : Nat) (f : Formula n) (hf : f.length≤widthBound n) :
    (solveDataC n f).2≤(n+1)*fullStage n (widthBound n) := by
  rw [solveDataC_cost]
  exact solveFullC_polynomial n f hf

-- A decoded terminal answer is also data: a state reference and a Boolean
-- environment. It does not contain a Lean function. query is its fixed code.
structure TerminalColorData (n : Nat) where
  state : Exec.State n
  assignment : AssignmentData n

def TerminalColorData.query {n : Nat} (answer : TerminalColorData n) : ColoringC n :=
  fun v =>
    let d := viewC answer.state v
    let q := answer.assignment.query v
    (decode d.1 q.1,d.2+q.2+3)

def terminalDataC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    Costed.Run (Option (TerminalColorData n)) :=
  let reduced := reduceC g s
  let answer := solveDataC n reduced.1
  (answer.1.map (fun a => ⟨s,a⟩),reduced.2+answer.2+3)

theorem terminalDataC_exact {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    ((terminalDataC g s).1.map TerminalColorData.query,(terminalDataC g s).2)=terminalFullC g s := by
  have h := solveDataC_exact n (reduceC g s).1
  dsimp only [terminalDataC,terminalFullC]
  rw [←h]
  cases ha : (solveDataC n (reduceC g s).1).1 with
  | none => rfl
  | some a => rfl

theorem terminalDataC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    (terminalDataC g s).1.map (fun a => eraseColoring a.query)=terminal g s := by
  have h := congrArg Prod.fst (terminalDataC_exact g s)
  have hv := terminalFullC_value g s
  rw [←h] at hv
  simpa only [Option.map_map,Function.comp_def] using hv

theorem terminalDataC_cost {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    (terminalDataC g s).2=(terminalFullC g s).2 :=
  congrArg Prod.snd (terminalDataC_exact g s)

theorem terminalDataC_polynomial {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    (terminalDataC g s).2≤terminalBudget n := by
  rw [terminalDataC_cost]
  exact terminalFullC_polynomial g s hs he

theorem TerminalColorData.query_bound {n : Nat} (a : TerminalColorData n) (v : Fin n) :
    (a.query v).2≤3*a.state.length+n+13 := by
  have h := (viewC_spec a.state v).2
  have hq := a.assignment.query_cost v
  have hv := v.isLt
  dsimp only [query]
  omega

theorem TerminalColorData.environment_size {n : Nat} (a : TerminalColorData n) :
    a.assignment.cells.length=n := a.assignment.cells_length

end SmallDiameterColoring.TwoSAT
