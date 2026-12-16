import SmallDiameterColoring.C65GainSamplingGrow21
import SmallDiameterColoring.C65GainSamplingSelectCost21
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open SamplingCost19 SamplingRAM20 Physical19 Physical20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def growGainNodeBudget21 (P : Program) (n k B : Nat) : Nat :=
  rejectFactor20 P n*rejectBudget19 n (3*n)+exitTime20 P n*exitBudget19 n (3*n) (3*n)+
    selectGainRowsBudget21 P n (3*n) (3*n) k B+
    (P.length+1)*(10^25*(n+10)^12+10^20*(n+10)^12)+12*scalarCeiling (n+3)+10000*(P.length+1)

theorem grow_gain_local_budget21 {n : Nat} (P : Program) (initial : Flat19 n)
    (hi : initial.domains.length≤3*n) (rows : List (Route n×Nat)) (B : Nat)
    (bits : (rows.map Prod.snd).sum≤2^B) (current : State n) (hc : current.length≤3*n) :
    growGainLocalPrice21 P initial rows current≤growGainNodeBudget21 P n rows.length B := by
  let J:=phaseFlat21 initial current
  have rBound : (reject19 current).2≤rejectBudget19 n (3*n) :=
    (reject_bound19 current).trans (by unfold rejectBudget19 ternaryBudget19;gcongr)
  have eBound : (exit19 initial.domains current).2≤exitBudget19 n (3*n) (3*n) :=
    (exit_bound19 initial.domains current).trans (by unfold exitBudget19 lostBudget19 measureBudget19 ternariesBudget19 ternaryBudget19;gcongr)
  have sBound := (select_gain_rows_budget21 P initial.domains J rows B bits hc).trans
    (show selectGainRowsBudget21 P n initial.domains.length current.length rows.length B≤
      selectGainRowsBudget21 P n (3*n) (3*n) rows.length B by
      unfold selectGainRowsBudget21 liveBudget19 pivotRowsBudget19 targetsBudget19 ternariesBudget19
        targetTestBudget19 ternaryBudget19
      gcongr)
  have shortBound:=gain_short_child_polynomial20 J hc
  have longBound:=gain_child_polynomial20 J hc
  have rPaid:=Nat.mul_le_mul_left (rejectFactor20 P n) rBound
  have ePaid:=Nat.mul_le_mul_left (exitTime20 P n) eBound
  have childrenPaid:=Nat.mul_le_mul_left (P.length+1) (Nat.add_le_add shortBound longBound)
  unfold growGainLocalPrice21 growGainNodeBudget21
  dsimp only [J] at sBound childrenPaid
  nlinarith only [rPaid,ePaid,sBound,childrenPaid]

/-- One uniform polynomial local budget is charged once for every physical node,
including rejected children. It is added over the tree, never multiplied per depth. -/
theorem grow_gain_price_addresses21 {n : Nat} (P : Program) (initial : Flat19 n)
    (hi : initial.domains.length≤3*n) (rows : List (Route n×Nat)) (B : Nat)
    (bits : (rows.map Prod.snd).sum≤2^B) (fuel : Nat) (current : State n) (hc : current.length≤3*n) :
    growGainPrice21 P initial rows fuel current≤growGainNodeBudget21 P n rows.length B*
      (growGain21 initial rows fuel current).addresses.length := by
  induction fuel generalizing current with
  | zero =>
    have localPaid:=grow_gain_local_budget21 P initial hi rows B bits current hc
    rw [growGainPrice21.eq_def,growGain21.eq_def]
    dsimp only
    split_ifs <;> simpa only [Controller18.PhaseTree18.addresses,List.length_singleton,Nat.mul_one] using localPaid
  | succ k ih =>
    have localPaid:=grow_gain_local_budget21 P initial hi rows B bits current hc
    rw [growGainPrice21.eq_def,growGain21.eq_def]
    dsimp only
    by_cases hr : (reject19 current).1=true
    · simpa only [hr,ite_true,Controller18.PhaseTree18.addresses,List.length_singleton,Nat.mul_one] using localPaid
    simp only [hr,Bool.false_eq_true,ite_false]
    by_cases he : (exit19 initial.domains current).1=true
    · simpa only [he,ite_true,Controller18.PhaseTree18.addresses,List.length_singleton,Nat.mul_one] using localPaid
    simp only [he,Bool.false_eq_true,ite_false]
    cases chosen : selectGainRows21 initial.domains (phaseFlat21 initial current) rows with
    | none => simpa only [Controller18.PhaseTree18.addresses,List.length_singleton,Nat.mul_one] using localPaid
    | some vc =>
      rcases vc with ⟨v,c⟩
      have shortPaid:=ih _ ((gain_short_child_shape20 (phaseFlat21 initial current) v c).1.length_le.trans hc)
      have longPaid:=ih _ ((gain_child_shape20 (phaseFlat21 initial current) v c).1.length_le.trans hc)
      simp only [Bool.false_eq_true,ite_false,Controller18.PhaseTree18.addresses,List.length_cons,List.length_append,List.length_map]
      calc
        _≤growGainNodeBudget21 P n rows.length B+
            growGainNodeBudget21 P n rows.length B*(growGain21 initial rows k (shortChildC19 (phaseFlat21 initial current) v c).1.domains).addresses.length+
            growGainNodeBudget21 P n rows.length B*(growGain21 initial rows k (childC19 (phaseFlat21 initial current) v c).1.domains).addresses.length :=
          Nat.add_le_add (Nat.add_le_add localPaid shortPaid) longPaid
        _=_ := by ring

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
