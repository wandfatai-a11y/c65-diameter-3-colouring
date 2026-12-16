import SmallDiameterColoring.C65GainSamplingWidth21
import SmallDiameterColoring.C65GainSamplingAggregate21

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open SamplingCost19 SamplingRAM20 Physical19 Physical20 Control21
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def gainNodeNatCoefficient21 (P : Program) : Nat :=10^100*(P.length+1)*3^60

theorem gain_node_actual_nat_polynomial21 (P : Program) (n k B : Nat)
    (hk : k≤n*n) (hb : B≤(n+2)*(n+1)) :
    growGainNodeBudget21 P n k B≤gainNodeNatCoefficient21 P*(n+100)^120 := by
  have h:=gain_node_actual_width_polynomial21 P n k B hk hb
  dsimp only [gainNodeRealCoefficient21] at h
  unfold gainNodeNatCoefficient21
  exact_mod_cast h

def gainForestPolynomialCoefficient21 (P : Program) : Nat :=
  (10*P.length+200)+loopFactor P 1*
    ((P.length+1)*(10^25*(sampleGainProgram21.length+1))+2*P.length+100+3+
      (P.length+1)*gainNodeNatCoefficient21 growGainProgram21+1)+2*P.length+100

theorem gain_forest_unit_polynomial21 (P : Program) (n k B : Nat)
    (hk : k≤n*n) (hb : B≤(n+2)*(n+1)) :
    gainForestUnit21 P n k B≤gainForestPolynomialCoefficient21 P*(n+100)^121 := by
  let Z:=(n+100)^121
  have zpos:1≤Z:=Nat.one_le_pow _ _ (by omega)
  have low10:(n+10)^10≤Z:=
    (Nat.pow_le_pow_left (by omega : n+10≤n+100) 10).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 10≤121))
  have low120:(n+100)^120≤Z:=Nat.pow_le_pow_right (by omega) (by decide : 120≤121)
  have low1:n+1≤Z:=(show n+1≤n+100 by omega).trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1≤n+100) (by decide : 1≤121))
  have setup:gainPhaseSetup21 P n≤((P.length+1)*(10^25*(sampleGainProgram21.length+1))+2*P.length+100)*Z := by
    have first:=Nat.mul_le_mul_left ((P.length+1)*(10^25*(sampleGainProgram21.length+1))) low10
    have fixed:=Nat.mul_le_mul_left (2*P.length+100) zpos
    unfold gainPhaseSetup21
    nlinarith only [first,fixed]
  have node0:=gain_node_actual_nat_polynomial21 growGainProgram21 n k B hk hb
  have node:gainPhaseNode21 P n k B≤((P.length+1)*gainNodeNatCoefficient21 growGainProgram21)*Z := by
    have pad:=Nat.mul_le_mul_left (gainNodeNatCoefficient21 growGainProgram21) low120
    have all:=Nat.mul_le_mul_left (P.length+1) (le_trans node0 pad)
    simpa only [gainPhaseNode21,Nat.mul_assoc] using all
  have first:=Nat.mul_le_mul_right (10*P.length+200) low1
  have fixed:=Nat.mul_le_mul_left (2*P.length+100) zpos
  have middle:=Nat.mul_le_mul_left (loopFactor P 1) (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add setup (Nat.mul_le_mul_left 3 zpos)) node) zpos)
  change gainForestUnit21 P n k B≤gainForestPolynomialCoefficient21 P*Z
  unfold gainForestUnit21 gainForestPolynomialCoefficient21
  nlinarith only [first,fixed,middle]

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
