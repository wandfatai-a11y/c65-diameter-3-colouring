import SmallDiameterColoring.C65GainSamplingForestCost21
import SmallDiameterColoring.C65SamplingBudgetComposition19
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open SamplingCost19 SamplingRAM20 Physical19 Physical20 Control21
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

def gainForestUnit21 (P : Program) (n k B : Nat) : Nat :=
  (n+1)*(10*P.length+200)+loopFactor P 1*(gainPhaseSetup21 P n+3+gainPhaseNode21 P n k B+1)+2*P.length+100

theorem forest_gain_price_aggregate21 {n : Nat} (P : Program) (initial : Flat19 n)
    (hi : initial.domains.length≤3*n) (rows : List (Route n×Nat)) (B : Nat)
    (bits : (rows.map Prod.snd).sum≤2^B) (seeds : List (Fin n)) (hs : seeds.length≤n) (fuel : Nat) :
    forestGainPrice21 P initial rows seeds fuel≤gainForestUnit21 P n rows.length B*
      (forestAddresses19 (forestGain21 initial rows seeds fuel)+1) := by
  let V:=forestAddresses19 (forestGain21 initial rows seeds fuel)
  have roots : 3^seeds.length≤V := by
    have h:=forest_roots_le_addresses19 (forestGain21 initial rows seeds fuel)
    rwa [forest_gain_length21] at h
  have color:=coloringsTime_bound P seeds.length
  have colorBound : coloringsTime P seeds.length≤(n+1)*(10*P.length+200)*V := by
    have h:=Nat.mul_le_mul_right (10*P.length+200) (Nat.mul_le_mul (Nat.add_le_add_right hs 1) roots)
    calc
      _≤(seeds.length+1)*3^seeds.length*(10*P.length+200) := color
      _≤(n+1)*V*(10*P.length+200) := h
      _=(n+1)*(10*P.length+200)*V := by ring
  have source:=forest_gain_price_budget21 P initial hi rows B bits seeds hs fuel
  have rootsPaid:=Nat.mul_le_mul_right (gainPhaseSetup21 P n+3) roots
  have loops:=Nat.mul_le_mul_left (loopFactor P 1)
    (Nat.add_le_add_right (Nat.add_le_add_right rootsPaid (gainPhaseNode21 P n rows.length B*V)) 1)
  dsimp only [V] at colorBound rootsPaid loops
  unfold gainForestBudget21 at source
  unfold gainForestUnit21
  nlinarith only [source,colorBound,loops]
end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
