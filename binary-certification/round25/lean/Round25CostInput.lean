import Round24Loader
import Round24CostApplications

namespace SmallDiameterColoring.SIM25.Cost

open SIM14 (Value listVal)
open SIM16.Binary SIM16.BinaryInput CommonMemory14 SIM23

/-- Selected external wire. It encodes the already expanded environment. -/
def expandedInput (env : List Value) : Value := listVal (env.map binaryTree)

def expandedWire (env : List Value) : List Bool := SIM24.Loader.wire (expandedInput env)

private theorem word_weight (bits : List Bool) :
    bits.length ≤ inputWeight15 (wordVal bits) := by
  induction bits with
  | nil => simp [wordVal_nil]
  | cons b bs ih =>
    rw [wordVal_cons]
    simp only [List.length_cons, inputWeight15]
    omega

private theorem tree_weight (v : Value) :
    inputWeight15 v ≤ inputWeight15 (binaryTree v) := by
  induction v with
  | nil => simp [binaryTree, inputWeight15]
  | nat n =>
    have h := word_weight n.bits
    rw [Nat.size_eq_bits_len] at h
    simp only [binaryTree, inputWeight15]
    omega
  | pair a b ha hb =>
    simp only [binaryTree, inputWeight15]
    omega

private theorem environment_weight (env : List Value) :
    inputWeight15 (listVal env) ≤ inputWeight15 (expandedInput env) := by
  induction env with
  | nil => exact Nat.le_refl _
  | cons v tail ih =>
    have h := tree_weight v
    change inputWeight15 v + inputWeight15 (listVal tail) + 1 ≤
      inputWeight15 (binaryTree v) + inputWeight15 (expandedInput tail) + 1
    omega

/-- The selected wire and the earlier source-value encoding have comparable lengths. -/
theorem expanded_wire_length (env : List Value) :
    (expandedWire env).length ≤ 24 * (valueBits (listVal env)).length ∧
    (valueBits (listVal env)).length ≤ 3 * (expandedWire env).length := by
  constructor
  · unfold expandedWire
    rw [SIM24.Loader.wire_length]
    have a := valueBits_length (expandedInput env)
    have b := bit_environment_weight env
    change inputWeight15 (expandedInput env) ≤ _ at b
    omega
  · exact (valueBits_length _).trans (Nat.mul_le_mul_left _
      ((environment_weight env).trans (SIM24.Loader.input_weight_wire _)))

/-- The finite machine loads the exact semantic heap and root for the expanded run.
    The root word here includes the loader delimiter. -/
theorem load_expanded_environment (env : List Value) :
    let init := initialize15 [] (expandedInput env)
    ∃ final : SIM24.Loader.Cfg,
      Nonempty (Turing.EvalsToInTime SIM24.Loader.step
        (Turing.initList SIM24.Loader.machine (expandedWire env))
        (some final) (220 * ((expandedWire env).length + 1)^2)) ∧
      SIM24.Loader.step final = none ∧
      final.stk 5 = Round23.Memory.heapCode init.memory ∧
      final.stk 1 = SIM24.Loader.refWord init.root ∧ final.stk 0 = [] ∧
      final.stk 3 = [] ∧ final.stk 4 = [] ∧
      InputBuild15 [] (expandedInput env) init.memory init.root init.cost :=
  SIM24.Loader.load_value (expandedInput env)

#print axioms expanded_wire_length
#print axioms load_expanded_environment

end SmallDiameterColoring.SIM25.Cost
