import SmallDiameterColoring.C65GainSamplingForest21
import SmallDiameterColoring.C65GainSamplingNodeCost21
import SmallDiameterColoring.C65SamplingForest19
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open SamplingCost19 SamplingRAM20 Physical19 Physical20 Control21
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def gainPhaseSetup21 (P : Program) (n : Nat) : Nat :=
  (P.length+1)*(10^25*(sampleGainProgram21.length+1)*(n+10)^10)+2*P.length+100

def gainPhaseNode21 (P : Program) (n k B : Nat) : Nat :=
  (P.length+1)*growGainNodeBudget21 growGainProgram21 n k B

theorem phase_gain_price_budget21 {n : Nat} (P : Program) (initial : Flat19 n)
    (hi : initial.domains.length≤3*n) (rows : List (Route n×Nat)) (B : Nat)
    (bits : (rows.map Prod.snd).sum≤2^B) (seeds : List (Fin n)) (hs : seeds.length≤n)
    (fuel : Nat) (a : Sampling.ColoringData n) (ha : a.depth≤n) :
    phaseGainPrice21 P initial rows seeds fuel a≤gainPhaseSetup21 P n+
      gainPhaseNode21 P n rows.length B*(phaseGain21 initial rows seeds fuel a).addresses.length := by
  have sample:=sample_gain_polynomial21 initial seeds a hi hs ha
  have grow:=grow_gain_price_addresses21 growGainProgram21 initial hi rows B bits fuel
    (sampleChildFlat21 initial seeds a).domains ((sample_child_shape21 initial seeds a).1.length_le.trans hi)
  have paid:=Nat.mul_le_mul_left (P.length+1) (Nat.add_le_add sample grow)
  unfold phaseGainPrice21 gainPhaseSetup21 gainPhaseNode21 phaseGain21
  nlinarith only [paid]

def gainForestBudget21 (P : Program) (n k B roots visits : Nat) : Nat :=
  coloringsTime P roots+loopFactor P 1*(3^roots*(gainPhaseSetup21 P n+3)+
    gainPhaseNode21 P n k B*visits+1)+2*P.length+100

theorem forest_gain_price_budget21 {n : Nat} (P : Program) (initial : Flat19 n)
    (hi : initial.domains.length≤3*n) (rows : List (Route n×Nat)) (B : Nat)
    (bits : (rows.map Prod.snd).sum≤2^B) (seeds : List (Fin n)) (hs : seeds.length≤n) (fuel : Nat) :
    forestGainPrice21 P initial rows seeds fuel≤
      gainForestBudget21 P n rows.length B seeds.length (forestAddresses19 (forestGain21 initial rows seeds fuel)) := by
  have mapped:=map_trees_cost19 (phaseGainRun21 P initial rows seeds fuel) (Sampling.coloringsDataC seeds).1
    (gainPhaseSetup21 P n) (gainPhaseNode21 P n rows.length B) (by
      intro a ha
      exact phase_gain_price_budget21 P initial hi rows B bits seeds hs fuel a
        ((Sampling.coloringsDataC_depth seeds a ha).2.le.trans hs))
  simp only [Sampling.coloringsDataC_length,Costed.mapM_value,phaseGainRun21] at mapped
  unfold forestGainPrice21 gainForestBudget21 forestGain21
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ mapped) _) _) _
end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
