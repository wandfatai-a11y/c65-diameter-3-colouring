import SmallDiameterColoring.C65GainSamplingNodeCost21
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open SamplingCost19 SamplingRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def gainGuardFormula21 (P : Program) (n R : Nat) : Nat :=
  ((R+emptyScanFactor P (n+3)+6*P.length+100)*(n*(9*n+14)+n+3))*rejectBudget19 n (3*n)+
    (2*(R+muScanStep P n*(n+1)+2*P.length+13)+2*P.length+100+3*scalarCeiling (8193*n+8192))*
      exitBudget19 n (3*n) (3*n)+12*scalarCeiling (n+3)+10000*(P.length+1)

theorem gain_guard_formula_mono21 (P : Program) (n R S : Nat) (bound : R≤S) :
    gainGuardFormula21 P n R≤gainGuardFormula21 P n S := by
  unfold gainGuardFormula21
  gcongr

theorem gain_guard_formula_polynomial21 (P : Program) (n : Nat) :
    gainGuardFormula21 P n (rangeTime P n)≤
      10000000000000000000000000000000000000000*(P.length+1)*(n+100)^20 := by
  calc
    _≤gainGuardFormula21 P n ((n+1)^2*(3*P.length+50+2*scalarCeiling n)) :=
      gain_guard_formula_mono21 P n _ _ (rangeTime_bound P n)
    _≤_ := by
      simp only [gainGuardFormula21,emptyScanFactor,emptyAtFactor,muScanStep,memFactor,eqBudget,
        rejectBudget19,exitBudget19,measureBudget19,ternariesBudget19,lostBudget19,ternaryBudget19,
        rangeBudget19,pairFee19,bitTariff19,indexBits19,scalarCeiling]
      generalize P.length=K
      ring_nf
      omega

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
