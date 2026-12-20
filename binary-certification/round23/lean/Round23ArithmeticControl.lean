import Round23Arithmetic

namespace SmallDiameterColoring.SIM23
open SIM14 (Program Expr)
open SIM14.HeapControl14 CommonMemory14 SIM16.Binary SIM16.Expansion

def bitFrame : Frame → Bool
  | .pairLeft e _ | .letE e _ => bitCode e
  | .ite yes no _ => bitCode yes && bitCode no
  | .argsHead es _ => bitCodes es
  | .binLeft .. | .binRight .. => false
  | _ => true

def bitMode : Mode → Bool
  | .eval _ e => bitCode e
  | .args _ es => bitCodes es
  | _ => true

def BitConfig (cfg : Config) : Prop :=
  bitMode cfg.mode = true ∧ cfg.stack.all bitFrame = true

set_option maxHeartbeats 1500000

theorem bit_config_step {p : Program} {a b : Config} (safe : BitProgram p)
    (initial : BitConfig a) (found : dataStep p a = some b) : BitConfig b := by
  obtain ⟨h, mode, stack⟩ := a
  rcases initial with ⟨modeSafe, stackSafe⟩
  cases mode with
  | eval env e =>
    cases e
    case var i =>
      obtain ⟨ptr, _, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨rfl, stackSafe⟩
    case bin op a b =>
      simp [bitMode,bitCode] at modeSafe
    all_goals
      cases found
      simp_all [BitConfig,bitMode,bitCode,bitFrame]
  | args env es =>
    cases es <;> cases found <;> simp_all [BitConfig,bitMode,bitCodes,bitFrame]
  | retArgs env =>
    cases stack with
    | nil => contradiction
    | cons frame stack =>
      simp only [List.all_cons,Bool.and_eq_true] at stackSafe
      cases frame
      case argsTail => cases found; exact ⟨rfl,stackSafe.2⟩
      case call label =>
        obtain ⟨body, f, rfl⟩ := Option.map_eq_some_iff.mp found
        exact ⟨safe label body f,stackSafe.2⟩
      all_goals contradiction
  | ret ptr =>
    cases stack with
    | nil => contradiction
    | cons frame stack =>
      simp only [List.all_cons,Bool.and_eq_true] at stackSafe
      cases frame
      case pairLeft | pairRight | isnil | letE | argsHead =>
        cases found
        simp_all [BitConfig,bitMode,bitFrame]
      case binLeft | binRight =>
        simp [bitFrame] at stackSafe
      case fst | snd =>
        simp only [dataStep] at found
        split at found <;> cases found
        exact ⟨rfl,stackSafe.2⟩
      case ite yes no env =>
        simp only [dataStep] at found
        split at found <;> cases found
        simp only [bitFrame,Bool.and_eq_true] at stackSafe
        refine ⟨?_,stackSafe.2⟩
        split <;> simp_all [bitMode]
      all_goals contradiction

theorem bit_config_trace {p : Program} {a b : Config} (safe : BitProgram p)
    (initial : BitConfig a) (trace : DataRuns p a b) : BitConfig b := by
  induction trace with
  | refl => exact initial
  | next step tail ih => exact ih (bit_config_step safe initial step)

theorem bit_program_cannot_execute_nat_instruction {p : Program} {a b : Config}
    (trace : DataRuns (bitProgram p) a b) (initial : BitConfig a) :
    (∀ env op x y, b.mode ≠ .eval env (.bin op x y)) ∧
      (∀ op right env, .binLeft op right env ∉ b.stack) ∧
      (∀ op ptr, .binRight op ptr ∉ b.stack) := by
  obtain ⟨modeSafe, stackSafe⟩ := bit_config_trace (arithmetic_append_safe p) initial trace
  refine ⟨?_,?_,?_⟩
  · intro env op x y he
    simp [he,bitMode,bitCode] at modeSafe
  · intro op right env member
    have h := List.all_eq_true.mp stackSafe (.binLeft op right env) member
    simp [bitFrame] at h
  · intro op ptr member
    have h := List.all_eq_true.mp stackSafe (.binRight op ptr) member
    simp [bitFrame] at h

theorem expanded_start_bit_config (h : Heap) (root : Nat) (entry : Expr) :
    BitConfig ⟨h,.eval root (expandExpr entry),[]⟩ :=
  ⟨expand_expr_bitCode entry,rfl⟩

private theorem boolean_data_allocate {h : Heap} {c : Cell}
    (old : BooleanHeap h) (cell : BooleanCell c) : BooleanHeap (allocateData h c).1 := by
  rw [allocateData_exact]
  exact boolean_allocate old cell

theorem bit_heap_step {p : Program} {a b : Config}
    (initial : BitConfig a) (heap : BooleanHeap a.heap)
    (found : dataStep p a = some b) : BooleanHeap b.heap := by
  obtain ⟨h, mode, stack⟩ := a
  rcases initial with ⟨modeSafe, stackSafe⟩
  cases mode with
  | eval env e =>
    cases e
    case var i =>
      obtain ⟨ptr, _, rfl⟩ := Option.map_eq_some_iff.mp found
      exact heap
    case lit n =>
      cases found
      exact boolean_data_allocate heap (show n ≤ 1 from of_decide_eq_true modeSafe)
    case bin op a b => simp [bitMode,bitCode] at modeSafe
    all_goals cases found; exact heap
  | args env es => cases es <;> cases found <;> exact heap
  | retArgs env =>
    cases stack with
    | nil => contradiction
    | cons frame stack =>
      cases frame
      case argsTail => cases found; exact boolean_data_allocate heap trivial
      case call label =>
        obtain ⟨body, _, rfl⟩ := Option.map_eq_some_iff.mp found
        exact heap
      all_goals contradiction
  | ret ptr =>
    cases stack with
    | nil => contradiction
    | cons frame stack =>
      simp only [List.all_cons,Bool.and_eq_true] at stackSafe
      cases frame
      case pairLeft | argsHead => cases found; exact heap
      case pairRight | letE => cases found; exact boolean_data_allocate heap trivial
      case isnil =>
        cases found
        exact boolean_data_allocate heap (by change (if ptr=0 then 1 else 0) ≤ 1; split <;> omega)
      case binLeft | binRight => simp [bitFrame] at stackSafe
      case fst | snd | ite =>
        simp only [dataStep] at found
        split at found <;> cases found
        exact heap
      all_goals contradiction

theorem bit_heap_trace {p : Program} {a b : Config} (safe : BitProgram p)
    (initial : BitConfig a) (heap : BooleanHeap a.heap)
    (trace : DataRuns p a b) : BooleanHeap b.heap := by
  induction trace with
  | refl => exact heap
  | next step tail ih =>
    exact ih (bit_config_step safe initial step) (bit_heap_step initial heap step)

#print axioms bit_config_step
#print axioms bit_program_cannot_execute_nat_instruction
#print axioms bit_heap_trace

end SmallDiameterColoring.SIM23
