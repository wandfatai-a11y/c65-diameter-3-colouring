import SmallDiameterColoring.C65GainSamplingSelectPolynomial21
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Direct bound for precisely the three reused primitives; no ordinary forest
or ordinary colour-selection implementation is imported for this estimate. -/
theorem gain_select_factors_direct21 (P : Program) (n : Nat) :
    liveFactor20 P n+pivotFactor20 P n+targetsFactor20 P n≤10^10*(P.length+1)*(n+100)^8 := by
  have hr:=rangeTime_bound P n
  have hr2:=Nat.mul_le_mul_left 2 hr
  simp only [liveFactor20,livePointFactor20,pivotFactor20,ternariesFactor20,adapterFactor20,
    ternaryFactor20,argmaxFactor20,sourceFactor20,sumFactor20,targetsFactor20,targetsScanFactor20,
    targetVertexFactor20,targetAnyFactor20,targetTestFactor20,loopFactor,memFactor,eqBudget,scalarCeiling] at hr hr2 ⊢
  generalize P.length=K at hr hr2 ⊢
  ring_nf at hr hr2 ⊢
  omega

theorem gain_select_factors_polynomial21 (P : Program) (n W : Nat) (width : n+100≤W) :
    liveFactor20 P n+pivotFactor20 P n+targetsFactor20 P n≤10^24*(P.length+1)*W^12 := by
  apply (gain_select_factors_direct21 P n).trans
  have positive : 1≤W := by omega
  have power : (n+100)^8≤W^12 := (Nat.pow_le_pow_left width 8).trans (Nat.pow_le_pow_right positive (by decide))
  exact Nat.mul_le_mul (Nat.mul_le_mul_right (P.length+1) (by norm_num : 10^10≤10^24)) power
end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
