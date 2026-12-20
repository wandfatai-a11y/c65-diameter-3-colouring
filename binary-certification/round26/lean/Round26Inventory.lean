import Round23ArithmeticControl

namespace SmallDiameterColoring.SIM26.Inventory

open SIM14 (Program Expr lookup)
open SIM14.HeapControl14 SIM23
open SIM16.Binary (bitCode)

inductive Case
  | varZero | varNext | varFault
  | literal | nilValue | pairPush | fstPush | sndPush | nilPush
  | binPush | itePush | bindPush | callPush
  | argsNil | argsCons | argsCollect | callEnter | callMissing | argsFault
  | done | pairSwitch | pairBuild | fstRead | fstFault | sndRead | sndFault
  | nilTest | binSwitch | binApply | binFault
  | iteSelect | iteFault | bindInstall | argsResume | retFault
  deriving DecidableEq, Fintype, Repr

/-- Enumeration used by the coverage ledger. Order is stable for comparisons
    with the physical dispatch table. -/
def rows : List Case :=
  [.varZero, .varNext, .varFault,
   .literal, .nilValue, .pairPush, .fstPush, .sndPush, .nilPush,
   .binPush, .itePush, .bindPush, .callPush,
   .argsNil, .argsCons, .argsCollect, .callEnter, .callMissing, .argsFault,
   .done, .pairSwitch, .pairBuild, .fstRead, .fstFault, .sndRead, .sndFault,
   .nilTest, .binSwitch, .binApply, .binFault,
   .iteSelect, .iteFault, .bindInstall, .argsResume, .retFault]

theorem row_exists (tag : Case) : tag ∈ rows := by
  cases tag <;> decide

theorem rows_nodup : rows.Nodup := by decide

theorem row_count : rows.length = 35 := rfl

inductive Outcome
  | advance | halt | fault
  deriving DecidableEq, Fintype, Repr

def outcome : Case → Outcome
  | .done => .halt
  | .varFault | .callMissing | .argsFault | .fstFault | .sndFault | .binFault
  | .iteFault | .retFault => .fault
  | _ => .advance

def classify (p : Program) (cfg : Config) : Case :=
  let h := cfg.heap
  match cfg.mode with
  | .eval env (.var i) =>
    if (readListData h env i).isSome then
      if i=0 then .varZero else .varNext
    else .varFault
  | .eval _ (.lit _) => .literal
  | .eval _ .nil => .nilValue
  | .eval _ (.pair ..) => .pairPush
  | .eval _ (.fst _) => .fstPush
  | .eval _ (.snd _) => .sndPush
  | .eval _ (.isnil _) => .nilPush
  | .eval _ (.bin ..) => .binPush
  | .eval _ (.ite ..) => .itePush
  | .eval _ (.letE ..) => .bindPush
  | .eval _ (.call ..) => .callPush
  | .args _ [] => .argsNil
  | .args _ (_::_) => .argsCons
  | .retArgs _ =>
    match cfg.stack with
    | .argsTail _::_ => .argsCollect
    | .call label::_ => if (lookup p label).isSome then .callEnter else .callMissing
    | _ => .argsFault
  | .ret ptr =>
    match cfg.stack with
    | [] => .done
    | .pairLeft ..::_ => .pairSwitch
    | .pairRight _::_ => .pairBuild
    | .fst::_ => match readData h ptr with
      | some (.pair ..) => .fstRead
      | _ => .fstFault
    | .snd::_ => match readData h ptr with
      | some (.pair ..) => .sndRead
      | _ => .sndFault
    | .isnil::_ => .nilTest
    | .binLeft ..::_ => .binSwitch
    | .binRight _ first::_ => match readData h first, readData h ptr with
      | some (.atom _), some (.atom _) => .binApply
      | _,_ => .binFault
    | .ite ..::_ => match readData h ptr with
      | some (.atom _) => .iteSelect
      | _ => .iteFault
    | .letE ..::_ => .bindInstall
    | .argsHead ..::_ => .argsResume
    | _ => .retFault

def legitimate (cfg : Config) : Bool :=
  match cfg.mode, cfg.stack with
  | .ret _, [] => true
  | _, _ => false

def executionOutcome (p : Program) (cfg : Config) : Outcome :=
  if (dataStep p cfg).isSome then .advance
  else if legitimate cfg then .halt else .fault

theorem classifier_exact (p : Program) (cfg : Config) :
    outcome (classify p cfg) = executionOutcome p cfg := by
  rcases cfg with ⟨h,m,k⟩
  cases m with
  | eval env e =>
    cases e <;> simp [classify,executionOutcome,dataStep,legitimate,outcome]
    case var i =>
      cases i <;> cases readListData h env _ <;> rfl
  | args env es =>
    cases es <;> rfl
  | retArgs ptr =>
    cases k with
    | nil => rfl
    | cons fr k =>
      cases fr <;> try rfl
      case call label => cases hz : lookup p label <;> simp [classify,executionOutcome,dataStep,legitimate,outcome,hz]
  | ret ptr =>
    cases k with
    | nil => rfl
    | cons fr k =>
      cases fr <;> try rfl
      case fst =>
        cases hz : readData h ptr with
        | none => simp [classify,executionOutcome,dataStep,legitimate,outcome,hz]
        | some c => cases c <;> simp [classify,executionOutcome,dataStep,legitimate,outcome,hz]
      case snd =>
        cases hz : readData h ptr with
        | none => simp [classify,executionOutcome,dataStep,legitimate,outcome,hz]
        | some c => cases c <;> simp [classify,executionOutcome,dataStep,legitimate,outcome,hz]
      case ite =>
        cases hz : readData h ptr with
        | none => simp [classify,executionOutcome,dataStep,legitimate,outcome,hz]
        | some c => cases c <;> simp [classify,executionOutcome,dataStep,legitimate,outcome,hz]
      case binRight op first =>
        cases hx : readData h first with
        | none => cases hy : readData h ptr <;> simp [classify,executionOutcome,dataStep,legitimate,outcome,hx,hy]
        | some x =>
          cases hy : readData h ptr with
          | none => cases x <;> simp [classify,executionOutcome,dataStep,legitimate,outcome,hx,hy]
          | some y => cases x <;> cases y <;> simp [classify,executionOutcome,dataStep,legitimate,outcome,hx,hy]
/-- An executable table whose alternatives cover the complete source transition,
    including malformed accesses and the distinction between halt and failure. -/
theorem classifier_covers (p : Program) (cfg : Config) :
    ∃! key : Case,
      key = classify p cfg ∧
      match outcome key with
      | .advance => ∃ dst, dataStep p cfg = some dst
      | .halt => dataStep p cfg = none ∧ legitimate cfg = true
      | .fault => dataStep p cfg = none ∧ legitimate cfg = false := by
  refine ⟨classify p cfg,⟨rfl,?_⟩,?_⟩
  · rw [classifier_exact]
    cases h : dataStep p cfg
    · cases k : legitimate cfg <;> simp [executionOutcome,h,k]
    · simp [executionOutcome,h]
  · intro y hy
    exact hy.1

def scalarOnly : Case → Bool
  | .binPush | .binSwitch | .binApply | .binFault => true
  | _ => false

def booleanRows : List Case := rows.filter (fun tag => !scalarOnly tag)

theorem boolean_row_count : booleanRows.length = 31 := rfl

theorem boolean_classifier (p : Program) (cfg : Config) (safe : BitConfig cfg) :
    scalarOnly (classify p cfg) = false := by
  rcases cfg with ⟨h,m,k⟩
  obtain ⟨modeSafe,stackSafe⟩ := safe
  cases m with
  | eval env e =>
    cases e <;> try rfl
    case var i =>
      simp only [classify]
      split
      · split <;> rfl
      · rfl
    case bin => simp [bitMode,bitCode] at modeSafe
  | args env es => cases es <;> rfl
  | retArgs ptr =>
    cases k with
    | nil => rfl
    | cons fr k =>
      cases fr <;> try rfl
      case call label => simp [classify]; split <;> rfl
  | ret ptr =>
    cases k with
    | nil => rfl
    | cons fr k =>
      cases fr <;> try rfl
      case binLeft => simp [bitFrame] at stackSafe
      case binRight => simp [bitFrame] at stackSafe
      case fst => simp [classify]; split <;> rfl
      case snd => simp [classify]; split <;> rfl
      case ite => simp [classify]; split <;> rfl

theorem reachable_boolean_classifier {p : Program} {a b : Config}
    (safe : BitConfig a) (run : DataRuns (SIM23.bitProgram p) a b) :
    scalarOnly (classify (SIM23.bitProgram p) b) = false :=
  boolean_classifier _ _ (bit_config_trace (arithmetic_append_safe p) safe run)

theorem reachable_boolean_row {p : Program} {a b : Config}
    (safe : BitConfig a) (run : DataRuns (SIM23.bitProgram p) a b) :
    classify (SIM23.bitProgram p) b ∈ booleanRows := by
  simp [booleanRows,row_exists,reachable_boolean_classifier safe run]

theorem reachable_literal_le_one {p : Program} {a b : Config} {env n : Nat}
    (safe : BitConfig a) (run : DataRuns (SIM23.bitProgram p) a b)
    (literal : b.mode = .eval env (.lit n)) : n ≤ 1 := by
  have mode := (bit_config_trace (arithmetic_append_safe p) safe run).1
  simpa [literal,bitMode,bitCode] using mode

#print axioms classifier_exact
#print axioms classifier_covers
#print axioms reachable_boolean_classifier

end SmallDiameterColoring.SIM26.Inventory


