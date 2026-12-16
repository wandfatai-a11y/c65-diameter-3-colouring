import SmallDiameterColoring.BinaryInput16

namespace SmallDiameterColoring.SIM16.BinaryInput
open SIM14 Binary CommonMemory14

-- Mathematical readback only. The executable parser above never invokes this
-- decoder, Nat.bits, or an unbounded arithmetic function as an instruction.
def readWord : Value → Option (List Bool)
  | .nil => some []
  | .pair (.nat 0) tail => (readWord tail).map (false::·)
  | .pair (.nat 1) tail => (readWord tail).map (true::·)
  | _ => none

theorem readWord_wordVal (bits : List Bool) : readWord (wordVal bits)=some bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [wordVal_cons,boolVal,readWord,ih]

def readTree : Value → Option Value
  | .pair .nil .nil => some .nil
  | .pair (.nat 0) word => (readWord word).map (fun bs => .nat (decode bs))
  | .pair (.nat 1) (.pair a b) => do
      let left ← readTree a
      let right ← readTree b
      pure (.pair left right)
  | _ => none

theorem readTree_binaryTree (v : Value) : readTree (binaryTree v)=some v := by
  induction v with
  | nil => rfl
  | nat n => simp [binaryTree,readTree,readWord_wordVal,decode_bits]
  | pair a b ia ib => simp [binaryTree,readTree,ia,ib]

theorem binaryTree_injective : Function.Injective binaryTree := by
  intro a b h
  have hh := congrArg readTree h
  simpa only [readTree_binaryTree,Option.some.injEq] using hh

theorem word_input_weight (bits : List Bool) :
    inputWeight15 (wordVal bits) ≤ 1+3*bits.length := by
  induction bits with
  | nil => simp only [wordVal_nil,inputWeight15,List.length_nil]; omega
  | cons b bs ih =>
    cases b <;> simp only [wordVal_cons,inputWeight15,boolVal,Bool.false_eq_true,
      ite_false,ite_true,Nat.size_zero,Nat.size_one,List.length_cons] <;> omega

theorem binaryTree_weight (v : Value) :
    inputWeight15 (binaryTree v) ≤ 8*(valueBits v).length := by
  induction v with
  | nil => simp only [binaryTree,valueBits,inputWeight15,List.length_cons,List.length_nil]; omega
  | nat n =>
    have hh := word_input_weight n.bits
    simp only [binaryTree,valueBits,inputWeight15,Nat.size_zero,List.length_cons,
      BinaryEquality10.frame_length]
    omega
  | pair a b ia ib =>
    simp only [binaryTree,valueBits,inputWeight15,Nat.size_one,List.length_cons,List.length_append]
    omega

theorem valueBits_length (v : Value) :
    (valueBits v).length ≤ 3*inputWeight15 v := by
  induction v with
  | nil => simp only [valueBits,inputWeight15,List.length_cons,List.length_nil]; omega
  | nat n =>
    simp only [valueBits,inputWeight15,List.length_cons,BinaryEquality10.frame_length,←Nat.size_eq_bits_len]
    omega
  | pair a b ia ib => simp only [valueBits,inputWeight15,List.length_cons,List.length_append]; omega

def inputBits {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : List Bool :=
  valueBits (listVal [SIM14.Input15.wireValue15 g s])

theorem inputBits_length {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    (inputBits g s).length ≤ 3*wireBudget15 n := by
  have wire := SIM14.Input15.wire_input_weight15 g s hs he
  have bound := valueBits_length (listVal [SIM14.Input15.wireValue15 g s])
  have weight : inputWeight15 (listVal [SIM14.Input15.wireValue15 g s]) ≤ wireBudget15 n := by
    change inputWeight15 (SIM14.Input15.wireValue15 g s)+1+1 ≤ inputBudget15 n+2
    omega
  exact bound.trans (Nat.mul_le_mul_left 3 weight)

-- This closes decoding of the promised input to the binary representation of
-- precisely the Value consumed by InputBuild15. It does not assert that the
-- source allocator has already been expanded into a binary machine trace.
theorem input_parser_loader_boundary {n : Nat} (p : Program)
    (cv : lookup p 500=some valueBody) (cf : lookup p 501=some frameBody)
    (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    let initial := wireInit15 g s
    ∃ t, Eval p [wordVal (inputBits g s)] valueBody
      (.pair (binaryTree (listVal [SIM14.Input15.wireValue15 g s])) (wordVal [])) t ∧
      t ≤ (3*p.length+90)*(3*wireBudget15 n) ∧
      readTree (binaryTree (listVal [SIM14.Input15.wireValue15 g s]))=
        some (listVal [SIM14.Input15.wireValue15 g s]) ∧
      InputBuild15 [] (listVal [SIM14.Input15.wireValue15 g s]) initial.memory initial.root initial.cost ∧
      EnvRoot initial.memory [SIM14.Input15.wireValue15 g s] initial.root ∧
      initial.cost ≤ wireInitCost15 n ∧ bits initial.memory ≤ wireInitBits15 n := by
  have trace := value_execution p cv cf (listVal [SIM14.Input15.wireValue15 g s]) []
  have cost := (parseTime_linear p (listVal [SIM14.Input15.wireValue15 g s])).trans
    (Nat.mul_le_mul_left (3*p.length+90) (inputBits_length g s hs he))
  obtain ⟨loader,rep,loaderCost,loaderBits⟩ := wire_input_initialization15 g s hs he
  refine ⟨_,?_,cost,readTree_binaryTree _,loader,rep,loaderCost,loaderBits⟩
  simpa only [List.append_nil,inputBits] using trace

end SmallDiameterColoring.SIM16.BinaryInput
