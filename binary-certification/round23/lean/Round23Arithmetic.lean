import Round23ArithmeticCatalog

namespace SmallDiameterColoring.SIM23
open SIM14 SIM16.Binary SIM16.Expansion

def bitProgram (source : Program) : Program :=
  expandProgram source ++ arithmeticEntries

def ScalarLabelsFree (source : Program) : Prop :=
  ∀ label ∈ arithmeticEntries.map Prod.fst, lookup source label = none

theorem scalar_labels_free_of_check (source : Program)
    (check : (arithmeticEntries.map Prod.fst).all
      (fun label => (lookup source label).isNone) = true) : ScalarLabelsFree source := by
  intro label mem
  have found := List.all_eq_true.mp check label mem
  cases h : lookup source label with
  | none => rfl
  | some e => simp [h] at found

theorem lookup_expand_missing {source : Program} {label : Nat}
    (missing : lookup source label = none) : lookup (expandProgram source) label = none := by
  induction source with
  | nil => rfl
  | cons entry tail ih =>
    by_cases equal : entry.1 = label
    · simp [lookup, equal] at missing
    · have mt : lookup tail label = none := by simpa [lookup, equal] using missing
      simpa [expandProgram, lookup, equal] using ih mt

theorem lookup_append_missing {source extension : Program} {label : Nat}
    (missing : lookup source label = none) :
    lookup (source ++ extension) label = lookup extension label := by
  induction source with
  | nil => rfl
  | cons entry tail ih =>
    by_cases equal : entry.1 = label
    · simp [lookup, equal] at missing
    · have mt : lookup tail label = none := by simpa [lookup, equal] using missing
      simpa [lookup, equal] using ih mt

theorem arithmetic_append_scalar {source : Program} (fresh : ScalarLabelsFree source) :
    ScalarCode (bitProgram source) := by
  have refineLookup : ∀ label ∈ arithmeticEntries.map Prod.fst,
      lookup (bitProgram source) label = lookup arithmeticEntries label := by
    intro label hl
    exact lookup_append_missing (lookup_expand_missing (fresh label hl))
  iterate 4 (all_goals (try constructor))
  all_goals rw [refineLookup _ (by decide)]; rfl

theorem arithmetic_append_safe (source : Program) : BitProgram (bitProgram source) := by
  intro label body code
  unfold lookup at code
  cases hf : (bitProgram source).find? (fun entry => entry.1 == label) with
  | none => simp [hf] at code
  | some entry =>
    have bodyEq : entry.2 = body := by simpa [hf] using code
    have member := List.mem_of_find?_eq_some hf
    change entry ∈ expandProgram source ++ arithmeticEntries at member
    have safe : bitCode entry.2 = true := by
      rcases List.mem_append.mp member with src | micro
      · obtain ⟨original, _, h⟩ := List.mem_map.mp src
        cases h
        exact expand_expr_bitCode original.2
      · exact (List.all_eq_true.mp arithmetic_bitCode) entry micro
    simpa only [bodyEq] using safe

theorem arithmetic_expand_run {source : Program} (fresh : ScalarLabelsFree source)
    {env : List Value} {e : Expr} {v : Value} {t : Nat} (run : Eval source env e v t) :
    ∃ u, Eval (bitProgram source) (env.map SIM16.BinaryInput.binaryTree)
      (expandExpr e) (SIM16.BinaryInput.binaryTree v) u ∧ u ≤ expansionFactor (bitProgram source) * t :=
  expand_eval (expanded_prefix_refines source arithmeticEntries) (arithmetic_append_scalar fresh) run

theorem scalar_result_bits_bound (op : BinOp) (a b : Nat) :
    (evalOp op a b).bits.length ≤ 2*(a.size+b.size+2) := by
  obtain ⟨raw, _, _, decoded, _, width⟩ :=
    raw_scalar_execution arithmeticEntries arithmetic_scalar_code op a b
  have cap : (decode raw).size ≤ raw.length := Nat.size_le.mpr (decode_lt_power raw)
  simpa only [← Nat.size_eq_bits_len, decoded] using cap.trans width

private theorem encoded_value_is_bit (v : Value) : BitValue (SIM16.BinaryInput.binaryTree v) := by
  induction v with
  | nil => exact ⟨trivial,trivial⟩
  | nat n => exact ⟨by change (0 : Nat) ≤ 1; omega,wordVal_bitValue n.bits⟩
  | pair a b ia ib => exact ⟨by change (1 : Nat) ≤ 1; omega,ia,ib⟩

theorem encoded_env_is_bit (env : List Value) :
    BitValue (listVal (env.map SIM16.BinaryInput.binaryTree)) := by
  induction env with
  | nil => trivial
  | cons head tail ih => exact ⟨encoded_value_is_bit head,ih⟩

open CommonMemory14 SIM16.BinaryInput in
/-- All atoms allocated by the bit-only refinement are Boolean. The loader
    here is the semantic heap constructor, with its existing priced trace. -/
theorem bit_eval_boolean_heap {source : Program} {env : List Value} {e : Expr} {v : Value} {t : Nat}
    (run : Eval (bitProgram source) (env.map binaryTree) (expandExpr e) (binaryTree v) t) :
    let input := listVal (env.map binaryTree)
    let initial := initialize15 [] input
    InputBuild15 [] input initial.memory initial.root initial.cost ∧
      ∃ h out ticks,
        HeapEval (bitProgram source) initial.memory initial.root (expandExpr e) h out ticks ∧
        Represents h out (binaryTree v) ∧ BooleanHeap h := by
  dsimp only
  have represented := (initialize_representation15 [] (listVal (env.map binaryTree))).1
  have booleanInput := boolean_initialize [] (listVal (env.map binaryTree))
    (by intro cell mem; contradiction) (encoded_env_is_bit env)
  exact ⟨initialize_trace15 [] _, restricted_eval_boolean_heap run
    (arithmetic_append_safe source) (expand_expr_bitCode e) _ _ represented booleanInput⟩

#print axioms closed_scalar_execution
#print axioms arithmetic_append_scalar
#print axioms arithmetic_append_safe
#print axioms arithmetic_expand_run
#print axioms scalar_result_bits_bound
#print axioms bit_eval_boolean_heap

end SmallDiameterColoring.SIM23
