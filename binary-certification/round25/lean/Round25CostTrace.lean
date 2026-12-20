import Round25CostInput
import Round23ArticleBridge
import Round24Cost

namespace SmallDiameterColoring.SIM25.Cost

open SIM14 (Value Program Expr listVal)
open SIM14.HeapControl14 CommonMemory14 SIM16.Binary SIM16.BinaryInput SIM16.Expansion SIM23

/-- An upper bound in the selected external wire length and the actual RAM tariff. -/
def tapePrice (p : Program) (e : Expr) (env : List Value) (T : Nat) : Nat :=
  bitPointerCoefficient (SIM14.Code.codeWidth (bitProgram p) (expandExpr e)) *
    (3 * (expandedWire env).length + expansionFactor (bitProgram p) * T + 1)^60

private theorem initialization_pays_weight (h : Heap) (v : Value) :
    inputWeight15 v ≤ (initialize15 h v).cost := by
  induction v generalizing h with
  | nil => exact le_rfl
  | nat n => simp only [inputWeight15, initialize15]; omega
  | pair a b left right =>
    have ha := left h
    have hb := right (initialize15 h a).memory
    simp only [inputWeight15, initialize15]
    omega

/-- The published total RAM tariff already pays for the input measure; the
    selected expanded wire has length at most 72 times that tariff. -/
theorem expanded_wire_paid_by_ram {p : Program} {e : Expr} {env : List Value}
    {cw T : Nat} {output : Value} (run : ArticleBoundary p e cw (listVal env) output T) :
    (expandedWire env).length ≤ 72*T := by
  obtain ⟨_, _, _, charge, _, _, _, _, total⟩ := run
  have w := initialization_pays_weight [] (listVal env)
  have bits := valueBits_length (listVal env)
  have lengthBound := (expanded_wire_length env).1
  omega

private theorem segment_le_halted {p : Program} {width spent charge : Nat}
    {start cfg final : Config} (segment : Runs p width spent start cfg)
    (execution : Runs p width charge start final) (halt : step p width final = none) :
    spent ≤ charge := by
  induction segment generalizing final charge with
  | refl => exact Nat.zero_le _
  | next first _ ih =>
    cases execution with
    | refl => rw [halt] at first; contradiction
    | next other tail =>
      obtain ⟨states, costs⟩ := Prod.mk.inj (Option.some.inj (first.symm.trans other))
      cases states
      cases costs
      exact Nat.add_le_add_left (ih tail halt) _

/-- All charged prefixes of the actual bit pointer execution have Boolean atoms,
    bit-only control and a packed mixed configuration within the same envelope. -/
theorem paid_expanded_trace {p : Program} {e : Expr} {env : List Value}
    {output : Value} {T : Nat} (paid : PaidBitPointerRun p env e output T) :
    let program := bitProgram p
    let entry := expandExpr e
    let width := SIM14.Code.codeWidth program entry
    let init := initialize15 [] (expandedInput env)
    let start : Config := ⟨init.memory, .eval init.root entry, []⟩
    let budget := tapePrice p e env T
    ∃ final pointer charge,
      Runs program width charge start ⟨final, .ret pointer, []⟩ ∧
      dataStep program ⟨final, .ret pointer, []⟩ = none ∧
      Represents final pointer (binaryTree output) ∧ init.cost + charge ≤ budget ∧
      ∀ (cfg : Config) (spent : Nat), Runs program width spent start cfg →
        BooleanHeap cfg.heap ∧ BitConfig cfg ∧
        ∃ word, MixedConfigWord program entry cfg word ∧
          word.length ≤ 2 * ((8 * (budget + 1) + 14) * (budget + 1) + 1) +
            2 * (budget + 1) * (16 * (controlConstant program entry + (budget + 1)) + 20) + 11 := by
  obtain ⟨_, final, pointer, charge, run, _, halt, result, safe, bound⟩ := paid
  have input := (expanded_wire_length env).2
  have enlarged : _ ≤ tapePrice p e env T := bound.trans (by
    unfold tapePrice
    gcongr)
  dsimp only
  refine ⟨final, pointer, charge, run, halt, result, enlarged, ?_⟩
  intro cfg spent segment
  have le := segment_le_halted segment run rfl
  obtain ⟨atoms, bitControl⟩ := safe cfg (erase_run segment)
  obtain ⟨word, relation, lengthBound⟩ := initialized_prefix_mixed_word (expandedInput env) segment
  have sumBound : (initialize15 [] (expandedInput env)).cost + spent + 1 ≤
      tapePrice p e env T + 1 := by
    exact Nat.add_le_add_right ((Nat.add_le_add_left le _).trans enlarged) _
  have spentBound : spent + 1 ≤ tapePrice p e env T + 1 := by omega
  exact ⟨atoms, bitControl, word, relation, lengthBound.trans (by gcongr)⟩

/-- Converting from the previous input measure changes only the constants in
    any fixed-degree overhead on the priced Boolean pointer execution. -/
theorem absorb_tape_price {p : Program} {e : Expr} {env : List Value}
    {T U A k : Nat} (bounded : U ≤ tapePrice p e env T) :
    let L := (expandedWire env).length
    let C := bitPointerCoefficient (SIM14.Code.codeWidth (bitProgram p) (expandExpr e))
    let F := expansionFactor (bitProgram p)
    A * (U + L + 1)^k ≤
      (A * (C * (F + 1)^60 + 1)^k * 3^(60*k)) * (T + L + 1)^(60*k) := by
  dsimp only
  let L := (expandedWire env).length
  have translated := SIM24.absorb_expanded_pointer_budget
    (A := A) (k := k) (L := 3 * L) bounded
  have enlarge : U + L + 1 ≤ U + 3 * L + 1 := by omega
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left enlarge k)).trans (translated.trans ?_)
  have scale : T + 3 * L + 1 ≤ 3 * (T + L + 1) := by omega
  have factor := Nat.pow_le_pow_left scale (60*k)
  rw [mul_pow] at factor
  rw [Nat.mul_assoc (A * _) (3 ^ (60*k))]
  exact Nat.mul_le_mul_left _ factor

/-- Absorption using the actual published tariff alone, including its input
    construction charge. The exponent remains independent of the instance. -/
theorem absorb_paid_ram {p : Program} {e : Expr} {env : List Value} {output : Value}
    {cw T U A k : Nat} (run : ArticleBoundary p e cw (listVal env) output T)
    (bounded : U ≤ tapePrice p e env T) :
    let L := (expandedWire env).length
    let C := bitPointerCoefficient (SIM14.Code.codeWidth (bitProgram p) (expandExpr e))
    let F := expansionFactor (bitProgram p)
    A * (U + L + 1)^k ≤
      (A * (C * (F + 1)^60 + 1)^k * 3^(60*k) * 73^(60*k)) * (T + 1)^(60*k) := by
  dsimp only
  have wire := expanded_wire_paid_by_ram run
  have enlarged : T + (expandedWire env).length + 1 ≤ 73 * (T + 1) := by omega
  have factor := Nat.pow_le_pow_left enlarged (60*k)
  rw [mul_pow] at factor
  refine (absorb_tape_price bounded).trans ?_
  rw [Nat.mul_assoc (A * _ * 3 ^ (60*k)) (73 ^ (60*k))]
  exact Nat.mul_le_mul_left _ factor

#print axioms paid_expanded_trace
#print axioms absorb_tape_price
#print axioms expanded_wire_paid_by_ram
#print axioms absorb_paid_ram

end SmallDiameterColoring.SIM25.Cost
