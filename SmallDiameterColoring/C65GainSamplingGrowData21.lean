import SmallDiameterColoring.C65GainSamplingSource21
import SmallDiameterColoring.C65GainOtherChildrenRAM20
import SmallDiameterColoring.C65SamplingGrow19
import SmallDiameterColoring.C65SamplingControl20

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SamplingCost19 SamplingRAM20 Physical19 Physical20
open Survival Persistence
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/-- Phase tables are immutable data, not a function or ancestor closure. -/
def phaseFlat21 {n : Nat} (initial : Flat19 n) (domains : State n) : Flat19 n :=
  {initial with domains:=domains}

theorem phase_flat_self21 {n : Nat} (s : Flat19 n) : phaseFlat21 s s.domains=s := by cases s;rfl

theorem phase_flat_rebase21 {n : Nat} (initial s : Flat19 n) (same : s.tables=initial.tables) :
    phaseFlat21 initial s.domains=s := by
  cases initial with
  | mk domains tables tr =>
    cases s with
    | mk ds ts sr =>
      dsimp only at same
      subst ts
      rfl

theorem gain_active_set21 {n : Nat} (s : Flat19 n) :
    activeSet s.domains=ternarySet (decode19 s) := by
  unfold activeSet
  rw [gain_active_vertices21]
  exact Phase18.encoded_active _

theorem gain_domain_measure21 {n : Nat} (s : Flat19 n) :
    mu s.domains=(ternarySet (decode19 s)).card := by
  rw [←activeVertices_length,gain_active_vertices21,activeVertices_length,encodedState_measure]

theorem gain_exit_source21 {n : Nat} (initial current : Flat19 n) :
    (exit19 initial.domains current.domains).1=Phase18.exit18 (decode19 initial) (decode19 current) := by
  rw [exit_value19]
  simp only [Controller18.exit18,Controller18.lost18,Phase18.exit18,Phase18.lost18,
    gain_domain_measure21,gain_active_set21]

/-- State-only tree representation reuses treeVal20; all table atoms remain in the
explicit immutable phase input. Both attempted children, including rejected ones,
are physically constructed and represented. -/
def growGain21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat)) :
    Nat → State n → Controller18.PhaseTree18 n
  | fuel,current =>
    if (reject19 current).1 then .rejected current else
    if (exit19 initial.domains current).1 then .exit current else
    match fuel with
    | 0 => .exit current
    | k+1 =>
      match selectGainRows21 initial.domains (phaseFlat21 initial current) rows with
      | none => .exit current
      | some (v,c) =>
        let short := (shortChildC19 (phaseFlat21 initial current) v c).1
        let long := (childC19 (phaseFlat21 initial current) v c).1
        .step current v c (growGain21 initial rows k short.domains) (growGain21 initial rows k long.domains)

def decodeGainTree21 {n : Nat} (initial : Flat19 n) : Controller18.PhaseTree18 n→Phase18.PhaseTree18 n
  | .rejected current => .rejected (decode19 (phaseFlat21 initial current))
  | .exit current => .exit (decode19 (phaseFlat21 initial current))
  | .step current v c left right =>
    .step (decode19 (phaseFlat21 initial current)) v c (decodeGainTree21 initial left) (decodeGainTree21 initial right)

theorem grow_gain_state21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat)) (fuel : Nat) (current : State n) :
    (growGain21 initial rows fuel current).state=current := by
  unfold growGain21
  split <;> try rfl
  split <;> try rfl
  cases fuel with
  | zero => rfl
  | succ k => cases h:selectGainRows21 initial.domains (phaseFlat21 initial current) rows with
    | none => rfl
    | some vc => cases vc;rfl

theorem decode_gain_tree_addresses21 {n : Nat} (initial : Flat19 n) (tree : Controller18.PhaseTree18 n) :
    (decodeGainTree21 initial tree).addresses=tree.addresses := by
  induction tree with
  | rejected s => rfl
  | exit s => rfl
  | step s v c l r ihl ihr => simp only [decodeGainTree21,Phase18.PhaseTree18.addresses,Controller18.PhaseTree18.addresses,ihl,ihr]

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
