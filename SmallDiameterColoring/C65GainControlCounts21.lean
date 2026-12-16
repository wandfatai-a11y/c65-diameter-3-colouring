import SmallDiameterColoring.C65GainControlData21
import SmallDiameterColoring.C65GainGlobalWork18

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Solver18 Phase18 Parameters18
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
noncomputable section

theorem gain_tree_exits_count21 {n : Nat} (tree : PhaseTree18 n) : tree.exits.length≤tree.addresses.length := by
  induction tree with
  | rejected I => simp [PhaseTree18.exits,PhaseTree18.addresses]
  | exit I => simp [PhaseTree18.exits,PhaseTree18.addresses]
  | step I v c left right il ir =>
    simp only [PhaseTree18.exits,PhaseTree18.addresses,List.length_append,List.length_cons,List.length_map]
    omega

theorem gain_forest_exits_count21 {n : Nat} (trees : List (PhaseTree18 n)) :
    (trees.flatMap PhaseTree18.exits).length≤forestVisits18 trees := by
  induction trees with
  | nil => simp [forestVisits18]
  | cons t ts ih =>
    have point:=gain_tree_exits_count21 t
    simp only [List.flatMap_cons,List.length_append,forestVisits18,List.map_cons,List.sum_cons] at *
    omega

theorem gain_direct_events_positive21 (p : Problem18) : 1≤directEvents18 p := by
  unfold directEvents18
  split
  · cases selectRule18 p.data with
    | some r => norm_num
    | none => cases gainForest18 p.data <;> simp <;> omega
  · exact Nat.le_add_right 1 (3^p.measure)

theorem native_children_direct_count21 (p : Problem18) (bs : List (NativeBranch21 p))
    (computed : nativeExpansion21 p=some bs) : bs.length≤directEvents18 p := by
  unfold nativeExpansion21 at computed
  split at computed
  · rename_i large
    cases chosen : selectRule18 p.data with
    | some r =>
      simp only [chosen,Option.some.injEq] at computed
      cases computed
      have length:=congrArg List.length (native_preliminary_source21 p r)
      have raw:=preliminary_raw_length18 p r
      simp only [List.length_map] at length
      simp only [directEvents18,large,chosen,ite_true]
      omega
    | none =>
      simp only [chosen] at computed
      cases forest : gainForest18 p.data with
      | none => simp only [forest,Option.map] at computed;contradiction
      | some trees =>
        simp only [forest,Option.map,Option.some.injEq] at computed
        cases computed
        have length:=gain_forest_exits_count21 trees
        simp only [List.length_map,directEvents18,large,chosen,forest,ite_true]
        omega
  · simp at computed

/-- The +1 in a local polynomial tariff costs a single absolute factor,
outside the complete recursive sum. -/
theorem direct_shift_absorption21 (p : Problem18) (K degree : Nat) :
    K*(directEvents18 p+1)^degree≤(K*2^degree)*(directEvents18 p)^degree := by
  have positive:=gain_direct_events_positive21 p
  have shift : directEvents18 p+1≤2*directEvents18 p := by omega
  calc
    _≤K*(2*directEvents18 p)^degree := Nat.mul_le_mul_left K (Nat.pow_le_pow_left shift degree)
    _=(K*2^degree)*(directEvents18 p)^degree := by rw [Nat.mul_pow];ac_rfl


/-- A terminal node has no uncharged macro tree. This identifies the concrete
node tariff with the same terminal event expression used by eventWork18. -/
theorem native_terminal_direct_events21 (p : Problem18) (terminal : nativeExpansion21 p=none) :
    directEvents18 p≤1+3^p.measure := by
  by_cases large : largeCheck18 p.measure=true
  · cases chosen : selectRule18 p.data with
    | some r =>
      simp only [nativeExpansion21,large,ite_true,chosen,Option.some_ne_none] at terminal
    | none =>
      cases forest : gainForest18 p.data with
      | none =>
        simp only [directEvents18,large,ite_true,chosen,forest]
        exact Nat.le_add_right 1 (3^p.measure)
      | some trees =>
        simp only [nativeExpansion21,large,ite_true,chosen,forest,Option.map,Option.some_ne_none] at terminal
  · simpa only [directEvents18,large,Bool.false_eq_true,ite_false] using Nat.le_refl (1+3^p.measure)

end
end SmallDiameterColoring.D3C65.Gain.Control21
