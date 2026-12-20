import Round23Arithmetic
import SmallDiameterColoring.BinaryInputCorrectness16

namespace SmallDiameterColoring.SIM23
open SIM14 SIM16.BinaryInput CommonMemory14
open SIM14.HeapControl14 SIM16.Expansion

theorem bit_environment_weight (env : List Value) :
    inputWeight15 (listVal (env.map binaryTree)) ≤ 8*(valueBits (listVal env)).length := by
  induction env with
  | nil => decide
  | cons head tail ih =>
    have w := binaryTree_weight head
    change inputWeight15 (binaryTree head) + inputWeight15 (listVal (tail.map binaryTree)) + 1
      ≤ 8*(valueBits (Value.pair head (listVal tail))).length
    simp only [valueBits,List.length_cons,List.length_append]
    omega

/-- The paid semantic heap initialization used by a bit-expanded Eval fits
    a sixth-degree tariff in the length of the selected binary encoding. -/
theorem bit_environment_initialization (env : List Value) :
    let sourceBits := valueBits (listVal env)
    let N := 8*sourceBits.length
    let input := listVal (env.map binaryTree)
    let initial := initialize15 [] input
    InputBuild15 [] input initial.memory initial.root initial.cost ∧
      EnvRoot initial.memory (env.map binaryTree) initial.root ∧
      initial.cost ≤ N*(1024*(N+4)^5+N+11) ∧ bits initial.memory ≤ N*(2*N+5)+1 :=
  bounded_input_initialization15 _ _ (bit_environment_weight env)

/-- Runs the bit-expanded program in the pointer evaluator, paying once for
    the semantic loader and once for the entire pointer trace. Encoding
    and scanning the tape are separate refinements of these primitives. -/
theorem bit_pointer_execution {source : Program} {env : List Value} {entry : Expr}
    {output : Value} {u : Nat}
    (executed : Eval (bitProgram source) (env.map binaryTree) (expandExpr entry)
      (binaryTree output) u) :
    let input := listVal (env.map binaryTree)
    let initial := initialize15 [] input
    let width := Code.codeWidth (bitProgram source) (expandExpr entry)
    let N := 8*(valueBits (listVal env)).length
    InputBuild15 [] input initial.memory initial.root initial.cost ∧
      ∃ final pointer charge,
        Runs (bitProgram source) width charge
          ⟨initial.memory,.eval initial.root (expandExpr entry),[]⟩ ⟨final,.ret pointer,[]⟩ ∧
        DataRuns (bitProgram source)
          ⟨initial.memory,.eval initial.root (expandExpr entry),[]⟩ ⟨final,.ret pointer,[]⟩ ∧
        dataStep (bitProgram source) ⟨final,.ret pointer,[]⟩ = none ∧
        Represents final pointer (binaryTree output) ∧
        initial.cost + charge ≤ N*(1024*(N+4)^5+N+11) +
          machineCoefficient14*(N*(2*N+5)+1+u+width+20)^30 := by
  dsimp only
  obtain ⟨boot, initialEnv, initialFee, memoryBound⟩ := bit_environment_initialization env
  obtain ⟨h, ptr, tick, priced, data, halt, represented, _, _, _, _, fee⟩ :=
    eval_pointer_execution executed _ _ initialEnv
  refine ⟨boot,h,ptr,tick,priced,data,halt,represented,Nat.add_le_add initialFee ?_⟩
  apply fee.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left _ _
  omega

def bitPointerCoefficient (width : Nat) : Nat :=
  8*(1024*12^5+19) + machineCoefficient14*(width+190)^30

/-- The bound for the translated pointer run has total degree 60 in the
    encoded input length and the translated Eval cost, for fixed code width.
    This bound counts heap tariffs, not transitions of a tape machine. -/
theorem bit_pointer_budget_poly60 (length u width : Nat) :
    let N := 8*length
    N*(1024*(N+4)^5+N+11) +
      machineCoefficient14*(N*(2*N+5)+1+u+width+20)^30
      ≤ bitPointerCoefficient width*(length+u+1)^60 := by
  let B := length+u+1
  have Bpos : 1 ≤ B := by dsimp [B]; omega
  have d2 : B ≤ B^2 := by simpa only [pow_one] using Nat.pow_le_pow_right Bpos (show 1 ≤ 2 by decide)
  have d5 : B ≤ B^5 := by simpa only [pow_one] using Nat.pow_le_pow_right Bpos (show 1 ≤ 5 by decide)
  have d6to60 : B^6 ≤ B^60 := Nat.pow_le_pow_right Bpos (by decide)
  let N := 8*length
  have wn : N ≤ 8*B := by dsimp [N,B]; omega
  have first : N+4 ≤ 12*B := by omega
  have second : N+11 ≤ 19*B^5 := by omega
  have baseCost : 1024*(N+4)^5+N+11 ≤ (1024*12^5+19)*B^5 := by
    have power := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left first 5)
    rw [mul_pow] at power
    calc
      _ ≤ 1024*(12^5*B^5) + 19*(B^5) := by omega
      _ = _ := by ring
  have boot : N*(1024*(N+4)^5+N+11) ≤ (8*(1024*12^5+19))*B^60 := by
    calc
      _ ≤ (8*B)*((1024*12^5+19)*B^5) := Nat.mul_le_mul wn baseCost
      _ = (8*(1024*12^5+19))*B^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ d6to60
  have cap : N*(2*N+5) ≤ 168*B^2 := by
    calc
      _ ≤ (8*B)*(21*B) := Nat.mul_le_mul wn (by omega)
      _ = _ := by ring
  have other : 1+u+width+20 ≤ (width+22)*B^2 := by
    have uCap : u ≤ B := by dsimp [B]; omega
    have constBound := Nat.mul_le_mul_left (width+21) (show 1 ≤ B^2 by omega)
    have combined : u+(width+21) ≤ B^2 + (width+21)*B^2 := by
      exact Nat.add_le_add (uCap.trans d2) (by simpa only [Nat.mul_one] using constBound)
    calc
      _ = u+(width+21) := by ring
      _ ≤ _ := combined
      _ = _ := by ring
  have inside : N*(2*N+5)+1+u+width+20 ≤ (width+190)*B^2 := by
    calc
      _ = N*(2*N+5) + (1+u+width+20) := by ring
      _ ≤ 168*B^2 + (width+22)*B^2 := Nat.add_le_add cap other
      _ = _ := by ring
  have work := Nat.mul_le_mul_left machineCoefficient14 (Nat.pow_le_pow_left inside 30)
  rw [mul_pow, ← pow_mul] at work
  calc
    _ ≤ (8*(1024*12^5+19))*B^60 + machineCoefficient14*((width+190)^30*B^60) :=
      Nat.add_le_add boot work
    _ = _ := by
      change _ = bitPointerCoefficient width*B^60
      simp only [bitPointerCoefficient,Nat.add_mul,Nat.mul_assoc]

#print axioms bit_environment_weight
#print axioms bit_environment_initialization
#print axioms bit_pointer_execution
#print axioms bit_pointer_budget_poly60

end SmallDiameterColoring.SIM23
