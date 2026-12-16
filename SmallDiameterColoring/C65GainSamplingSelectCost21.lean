import SmallDiameterColoring.C65GainSamplingSelect21

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SIM14.Arithmetic
open SamplingCost19 SamplingRAM20 Physical19 Physical20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def selectGainRowsBudget21 (P : Program) (n L0 L k B : Nat) : Nat :=
  liveFactor20 P n*liveBudget19 n L k+
    pivotFactor20 P n*pivotRowsBudget19 n L0 k B+
    targetsFactor20 P n*targetsBudget19 n L k+
    (P.length+1)*(10^45*(n+10)^20)+10*P.length+500

/-- Fixed explicit source-list and bit-size budget, covering rejected colour
trials as well as the selected colour. -/
theorem select_gain_rows_budget21 {n : Nat} (P : Program) (initial : State n)
    (current : Flat19 n) (rows : List (Route n×Nat)) (B : Nat)
    (bits : (rows.map Prod.snd).sum≤2^B) (hl : current.domains.length≤3*n) :
    selectGainRowsPrice21 P initial current rows≤
      selectGainRowsBudget21 P n initial.length current.domains.length rows.length B := by
  let live:=liveRows19 current.domains rows
  let pivot:=pivotRows19 initial live.1
  have liveCost:=live_rows_bound19 current.domains rows
  have length : live.1.length≤rows.length := by
    change (liveRows19 current.domains rows).1.length≤_
    rw [liveRows19,Costed.filterM_value]
    exact List.length_filter_le _ _
  have small : (live.1.map Prod.snd).sum≤2^B := by
    change ((liveRows19 current.domains rows).1.map Prod.snd).sum≤_
    rw [liveRows19,Costed.filterM_value]
    exact (filtered_mass_le19 _ _).trans bits
  have pivotCost : pivot.2≤pivotRowsBudget19 n initial.length rows.length B :=
    (pivot_rows_bound19 initial live.1 B small).trans (by unfold pivotRowsBudget19 sourceRowsBudget19;gcongr)
  have livePaid:=Nat.mul_le_mul_left (liveFactor20 P n) liveCost
  have pivotPaid:=Nat.mul_le_mul_left (pivotFactor20 P n) pivotCost
  unfold selectGainRowsPrice21
  dsimp only
  cases choice : pivot.1 with
  | none =>
    dsimp only [pivot,live] at choice pivotPaid
    dsimp only
    unfold selectGainRowsBudget21
    omega
  | some v =>
    let targets:=targetsRows19 current.domains v live.1
    have targetCost : targets.2≤targetsBudget19 n current.domains.length rows.length :=
      (targets_bound19 current.domains v live.1).trans (by unfold targetsBudget19;gcongr)
    have targetPaid:=Nat.mul_le_mul_left (targetsFactor20 P n) targetCost
    have colorCost:=gain_choose_color_polynomial20 current targets.1 (targets_nodup19 _ _ _) hl
    have colorPaid:=Nat.mul_le_mul_left (P.length+1) colorCost
    dsimp only [pivot,live] at choice pivotPaid
    dsimp only
    unfold selectGainRowsBudget21
    dsimp only [targets,live] at targetPaid colorPaid ⊢
    nlinarith only [livePaid,pivotPaid,targetPaid,colorPaid]

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
