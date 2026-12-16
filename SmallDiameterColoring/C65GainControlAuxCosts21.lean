import SmallDiameterColoring.C65GainGlobalExecution21
import SmallDiameterColoring.C65GainCalledBounds21
import SmallDiameterColoring.C65GainControlAccounting21
import SmallDiameterColoring.C65GainControlCounts21
import SmallDiameterColoring.C65OrdinaryControlAuxCosts20

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SIM14.Arithmetic Solver18
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
noncomputable section
attribute [local irreducible] gainControlProgram21 nodeCoefficient21 gainLeafCoefficient21

def gainRejectCoefficient21 : Nat :=10^10*(gainControlProgram21.length+1)
def gainOverheadCoefficient21 : Nat :=10^6*(gainControlProgram21.length+1)
def gainLeafCostCoefficient21 : Nat :=(gainControlProgram21.length+1)*gainLeafCoefficient21
def gainScanCoefficient21 : Nat :=
  (gainControlProgram21.length+1)*
    ((gainFrameProgram21.length+1)*(10^15*(gainReconstructionProgram21.length+1))+gainFrameProgram21.length+200)+
    3*gainControlProgram21.length+120
def gainNodeEventCoefficient21 : Nat :=16*(gainControlProgram21.length+1)*nodeCoefficient21

attribute [local irreducible] gainFrameProgram21 gainReconstructionProgram21
  gainRejectCoefficient21 gainOverheadCoefficient21 gainLeafCostCoefficient21
  gainScanCoefficient21 gainNodeEventCoefficient21
  rejectionTime15 gainSolveOverhead21 gainScanFee21

private theorem gain_reject_aux_bound21 (N n : Nat) (hn : n≤N) :
    rejectionTime15 gainControlProgram21 n≤gainRejectCoefficient21*(N+100)^170 := by
  generalize hZ : (N+100)^170=Z
  have power : (n+5)^11≤Z := by
    have raw : (n+5)^11≤(N+100)^170 :=
      (Nat.pow_le_pow_left (by omega : n+5≤N+100) 11).trans
        (Nat.pow_le_pow_right (by omega) (by decide : 11≤170))
    exact hZ ▸ raw
  have raw := rejectionTime_polynomial15 gainControlProgram21 n
  have scaled := Nat.mul_le_mul_left (10^10*(gainControlProgram21.length+1)) power
  unfold gainRejectCoefficient21
  exact le_trans raw scaled

private theorem gain_overhead_aux_bound21 (N fuel : Nat) (hf : fuel≤N+1) :
    gainSolveOverhead21 gainControlProgram21 fuel≤gainOverheadCoefficient21*(N+100)^170 := by
  generalize hZ : (N+100)^170=Z
  have power : (N+100)^3≤Z := by
    have raw : (N+100)^3≤(N+100)^170 := Nat.pow_le_pow_right (by omega) (by decide : 3≤170)
    exact hZ ▸ raw
  have raw : gainSolveOverhead21 gainControlProgram21 fuel≤
      (10^6*(gainControlProgram21.length+1))*(N+100)^3 := by
    simpa only [gainSolveOverhead21,OrdinaryControl20.solveOverhead20] using
      OrdinaryControl20.solve_overhead_polynomial20 gainControlProgram21 fuel N hf
  have scaled := Nat.mul_le_mul_left (10^6*(gainControlProgram21.length+1)) power
  unfold gainOverheadCoefficient21
  exact le_trans raw scaled

private theorem gain_scan_formula21 (n : Nat) :
    gainScanFee21 gainControlProgram21 n=
      ((gainControlProgram21.length+1)*((gainFrameProgram21.length+1)*
        (10^15*(gainReconstructionProgram21.length+1))))*(n+10)^8+
      ((gainControlProgram21.length+1)*(gainFrameProgram21.length+200)+
        (3*gainControlProgram21.length+120)) := by
  unfold gainScanFee21 gainReturnedFee21 gainFrameFee21
  ring

private theorem gain_scan_aux_bound21 (N n : Nat) (hn : n≤N) :
    gainScanFee21 gainControlProgram21 n≤gainScanCoefficient21*(N+100)^170 := by
  generalize hZ : (N+100)^170=Z
  have zp : 1≤Z := by
    have raw : 1≤(N+100)^170 := Nat.one_le_pow _ _ (by omega)
    exact hZ ▸ raw
  have power : (n+10)^8≤Z := by
    have raw : (n+10)^8≤(N+100)^170 :=
      (Nat.pow_le_pow_left (by omega : n+10≤N+100) 8).trans
        (Nat.pow_le_pow_right (by omega) (by decide : 8≤170))
    exact hZ ▸ raw
  let P:=gainControlProgram21
  let F:=(gainFrameProgram21.length+1)*(10^15*(gainReconstructionProgram21.length+1))
  let C:=gainFrameProgram21.length+200
  let D:=3*P.length+120
  have body : ((P.length+1)*F)*(n+10)^8≤((P.length+1)*F)*Z :=
    Nat.mul_le_mul_left ((P.length+1)*F) power
  have fixed : (P.length+1)*C+D≤((P.length+1)*C+D)*Z :=
    Nat.le_mul_of_pos_right _ (by omega : 0<Z)
  have coefficient : ((P.length+1)*F)+((P.length+1)*C+D)=gainScanCoefficient21 := by
    unfold gainScanCoefficient21
    dsimp only [F,C,D,P]
    ring
  have formula : gainScanFee21 P n=((P.length+1)*F)*(n+10)^8+((P.length+1)*C+D) :=
    gain_scan_formula21 n
  calc
    gainScanFee21 P n=((P.length+1)*F)*(n+10)^8+((P.length+1)*C+D) := formula
    _≤((P.length+1)*F)*Z+((P.length+1)*C+D)*Z := Nat.add_le_add body fixed
    _=(((P.length+1)*F)+((P.length+1)*C+D))*Z := (Nat.add_mul _ _ _).symm
    _=gainScanCoefficient21*Z := congrArg (fun c:Nat=>c*Z) coefficient

theorem gain_called_auxiliary_bounds21 {initial : Problem18} {fuel : Nat} {p : Problem18}
    (called : Called18 initial fuel p) :
    rejectionTime15 gainControlProgram21 p.vertices≤gainRejectCoefficient21*(initial.vertices+100)^170 ∧
    gainSolveOverhead21 gainControlProgram21 fuel≤gainOverheadCoefficient21*(initial.vertices+100)^170 ∧
    gainScanFee21 gainControlProgram21 p.vertices≤gainScanCoefficient21*(initial.vertices+100)^170 := by
  have size:=gain_called_size_fuel21 called
  exact ⟨gain_reject_aux_bound21 initial.vertices p.vertices size.1,
    gain_overhead_aux_bound21 initial.vertices fuel size.2,
    gain_scan_aux_bound21 initial.vertices p.vertices size.1⟩

theorem gain_called_node_bound21 {initial : Problem18} {fuel : Nat} {p : Problem18}
    (called : Called18 initial fuel p) :
    gainControlNodeTariff21 p≤gainNodeEventCoefficient21*(initial.vertices+100)^170*(directEvents18 p)^4 := by
  have hn:=(gain_called_size_fuel21 called).1
  let Z:=(initial.vertices+100)^170
  have size:gainControlNodeTariff21 p≤
      ((gainControlProgram21.length+1)*nodeCoefficient21)*Z*(directEvents18 p+1)^4 := by
    have power:(p.vertices+100)^170≤Z:=Nat.pow_le_pow_left (by omega) 170
    unfold gainControlNodeTariff21 nodeTariff21
    calc
      _=((gainControlProgram21.length+1)*nodeCoefficient21)*(p.vertices+100)^170*(directEvents18 p+1)^4 := by
        simp only [Nat.mul_assoc]
      _≤_:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ power)
  have shift:=direct_shift_absorption21 p (((gainControlProgram21.length+1)*nodeCoefficient21)*Z) 4
  apply size.trans
  simpa only [gainNodeEventCoefficient21,Nat.reducePow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using shift

theorem gain_called_leaf_bound21 {initial : Problem18} {fuel : Nat} {p : Problem18}
    (called : Called18 initial fuel p) :
    gainLeafBudget21 gainControlProgram21 p≤
      gainLeafCostCoefficient21*(initial.vertices+100)^170*(1+3^p.measure)^4 := by
  have hn:=(gain_called_size_fuel21 called).1
  have size:(p.vertices+10)^28≤(initial.vertices+100)^170 :=
    (Nat.pow_le_pow_left (by omega) 28).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have pow:3^p.measure+1≤(1+3^p.measure)^4 := by
    rw [Nat.add_comm (3^p.measure) 1]
    exact Nat.le_self_pow (by decide : (4:Nat)≠0) _
  have bound:=Nat.mul_le_mul (Nat.mul_le_mul_left gainLeafCostCoefficient21 size) pow
  simpa only [gainLeafBudget21,gainLeafCostCoefficient21,Nat.mul_assoc] using bound

end
end SmallDiameterColoring.D3C65.Gain.Control21
