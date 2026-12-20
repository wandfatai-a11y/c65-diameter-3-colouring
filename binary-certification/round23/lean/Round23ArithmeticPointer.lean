import Round23ArithmeticControl
import Round23ArithmeticInput
import SmallDiameterColoring.PropagationProgram14

namespace SmallDiameterColoring.SIM23
open SIM14 SIM14.Propagation SIM16.BinaryInput SIM16.Expansion
open SIM16.Binary CommonMemory14

def BitBoundedRun (source : Program) (env : List Value) (entry : Expr)
    (output : Value) (budget : Nat) : Prop :=
  BoundedRun (bitProgram source) (env.map binaryTree) (expandExpr entry)
    (binaryTree output) (expansionFactor (bitProgram source) * budget)

theorem arithmetic_expand_bounded {source : Program} (free : ScalarLabelsFree source)
    {env : List Value} {entry : Expr} {output : Value} {budget : Nat}
    (run : BoundedRun source env entry output budget) :
    BitBoundedRun source env entry output budget := by
  obtain ⟨t, execution, fee⟩ := run
  obtain ⟨u, refined, bound⟩ := arithmetic_expand_run free execution
  exact ⟨u,refined,bound.trans (Nat.mul_le_mul_left _ fee)⟩

open HeapControl14 in
/-- Paid initialization, a halting pointer execution, and a represented
    result in the binary value code. Every reachable prefix uses Boolean
    atoms and bit-only syntax. The bound counts heap tariffs. -/
def PaidBitPointerRun (source : Program) (env : List Value) (entry : Expr)
    (output : Value) (budget : Nat) : Prop :=
  let program := bitProgram source
  let lowered := expandExpr entry
  let width := Code.codeWidth program lowered
  let input := listVal (env.map binaryTree)
  let initial := initialize15 [] input
  let start : HeapControl14.Config := ⟨initial.memory,.eval initial.root lowered,[]⟩
  InputBuild15 [] input initial.memory initial.root initial.cost ∧
    ∃ final pointer charge,
      Runs program width charge start ⟨final,.ret pointer,[]⟩ ∧
      DataRuns program start ⟨final,.ret pointer,[]⟩ ∧
      dataStep program ⟨final,.ret pointer,[]⟩ = none ∧
      Represents final pointer (binaryTree output) ∧
      (∀ reached, DataRuns program start reached → BooleanHeap reached.heap ∧ BitConfig reached) ∧
      initial.cost + charge ≤ bitPointerCoefficient width *
        ((valueBits (listVal env)).length + expansionFactor program * budget + 1)^60

set_option maxHeartbeats 500000 in
theorem bounded_bit_pointer_execution {source : Program} {env : List Value} {entry : Expr}
    {output : Value} {budget : Nat} (run : BitBoundedRun source env entry output budget) :
    PaidBitPointerRun source env entry output budget := by
  obtain ⟨u, execution, compileCost⟩ := run
  obtain ⟨boot, final, ptr, tick, priced, data, halt, represented, charge⟩ :=
    bit_pointer_execution execution
  refine ⟨boot,final,ptr,tick,priced,data,halt,represented,?_,?_⟩
  · intro reached trace
    have initial := expanded_start_bit_config
      (initialize15 [] (listVal (env.map binaryTree))).memory
      (initialize15 [] (listVal (env.map binaryTree))).root entry
    have emptyBool : BooleanHeap [] := by
      intro _ member
      cases member
    have heapBits := boolean_initialize [] (listVal (env.map binaryTree))
      emptyBool (encoded_env_is_bit env)
    exact ⟨bit_heap_trace (arithmetic_append_safe source) initial heapBits trace,
      bit_config_trace (arithmetic_append_safe source) initial trace⟩
  · have mono := Nat.add_le_add_right
      (Nat.add_le_add_left compileCost (valueBits (listVal env)).length) 1
    exact charge.trans ((bit_pointer_budget_poly60 _ _ _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mono 60)))

#print axioms bounded_bit_pointer_execution

end SmallDiameterColoring.SIM23
