import SmallDiameterColoring.C65SamplingForest20
import SmallDiameterColoring.C65SamplingChoosePolynomial20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem forest_factor_polynomial20 (P : Program) (n : Nat) :
    forestFactor20 P n≤1000000000000000000000000*(P.length+1)*(n+100)^12 := by
  have hr:=rangeTime_bound P n
  have hr1:=Nat.mul_le_mul_left n hr
  have hr2:=Nat.mul_le_mul_left (n*n) hr
  simp only [forestFactor20,phaseFactor20,growFactor20,rejectFactor20,rejectFactor,emptyScanFactor,emptyAtFactor,
    exitTime20,muTime,muScanStep,selectFactor20,liveFactor20,livePointFactor20,pivotFactor20,
    ternariesFactor20,adapterFactor20,ternaryFactor20,argmaxFactor20,sourceFactor20,sumFactor20,
    targetsFactor20,targetsScanFactor20,targetVertexFactor20,targetAnyFactor20,targetTestFactor20,
    colorReserve20,loopFactor,memFactor,eqBudget,scalarCeiling] at hr hr1 hr2 ⊢
  generalize P.length=K at hr hr1 hr2 ⊢
  ring_nf at hr hr1 hr2 ⊢
  omega

theorem forest_factor_physical20 (P : Program) (n N : Nat) (hn : n≤N) :
    forestFactor20 P n≤1000000000000000000000000*(P.length+1)*(N+100)^12 :=
  (forest_factor_polynomial20 P n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 12))

end SmallDiameterColoring.D3C65.SamplingRAM20
