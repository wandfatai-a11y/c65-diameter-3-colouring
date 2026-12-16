import SmallDiameterColoring.C65GainSamplingGrowData21

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SamplingCost19 SamplingRAM20 Physical19 Physical20
open Survival Persistence
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem phase_flat_short21 {n : Nat} (initial : Flat19 n) (current : State n) (v : Fin n) (c : Color) :
    phaseFlat21 initial (shortChildC19 (phaseFlat21 initial current) v c).1.domains=
      (shortChildC19 (phaseFlat21 initial current) v c).1 :=
  phase_flat_rebase21 _ _ (gain_short_child_shape20 _ _ _).2

theorem phase_flat_long21 {n : Nat} (initial : Flat19 n) (current : State n) (v : Fin n) (c : Color) :
    phaseFlat21 initial (childC19 (phaseFlat21 initial current) v c).1.domains=
      (childC19 (phaseFlat21 initial current) v c).1 :=
  phase_flat_rebase21 _ _ (gain_child_shape20 _ _ _).2

/-- Exact source tree, not merely its exits: both rejected branches, order,
pivots, colours, target migration and every intermediate state are preserved. -/
theorem decode_gain_grow_source21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat))
    (paths : Finset (Route n))
    (rep : RowsRepresent19 (shadowGraph (decode19 initial)) (encodedState (decode19 initial)) rows paths)
    (subset : ∀r∈paths,r∈selectedPaths (shadowGraph (decode19 initial)) (encodedState (decode19 initial)))
    (fuel : Nat) (current : State n) :
    decodeGainTree21 initial (growGain21 initial rows fuel current)=
      Phase18.grow18 (decode19 initial) paths fuel (decode19 (phaseFlat21 initial current)) := by
  induction fuel generalizing current with
  | zero =>
    have rejectEq : (reject19 current).1=rejected (decode19 (phaseFlat21 initial current)) := by
      rw [reject_value19]
      exact flat_reject_source20 (phaseFlat21 initial current)
    have exitEq : (exit19 initial.domains current).1=Phase18.exit18 (decode19 initial) (decode19 (phaseFlat21 initial current)) :=
      gain_exit_source21 initial (phaseFlat21 initial current)
    rw [growGain21,Phase18.grow18]
    rw [rejectEq,exitEq]
    split <;> try rfl
    split <;> rfl
  | succ k ih =>
    have rejectEq : (reject19 current).1=rejected (decode19 (phaseFlat21 initial current)) := by
      rw [reject_value19]
      exact flat_reject_source20 (phaseFlat21 initial current)
    have exitEq : (exit19 initial.domains current).1=Phase18.exit18 (decode19 initial) (decode19 (phaseFlat21 initial current)) :=
      gain_exit_source21 initial (phaseFlat21 initial current)
    rw [growGain21,Phase18.grow18]
    rw [rejectEq,exitEq]
    split <;> try rfl
    split <;> try rfl
    rw [select_gain_rows_source21 initial (phaseFlat21 initial current) rows paths rep subset]
    cases selected : Phase18.select18 (decode19 initial) (decode19 (phaseFlat21 initial current)) paths with
    | none => rfl
    | some vc =>
      rcases vc with ⟨v,c⟩
      dsimp only [decodeGainTree21]
      rw [ih,ih,phase_flat_short21,phase_flat_long21,shortChild_source19,child_source19]

theorem decode_gain_tree_exits21 {n : Nat} (initial : Flat19 n) (tree : Controller18.PhaseTree18 n) :
    (decodeGainTree21 initial tree).exits=tree.exits.map (fun s=>decode19 (phaseFlat21 initial s)) := by
  induction tree with
  | rejected s => rfl
  | exit s => rfl
  | step s v c l r ihl ihr =>
    simp only [decodeGainTree21,Phase18.PhaseTree18.exits,Controller18.PhaseTree18.exits,List.map_append,ihl,ihr]

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
