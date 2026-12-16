import SmallDiameterColoring.C65GainClassTargetsRAM21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem class_targets_polynomial21 {n : Nat} (s : Flat19 n) (ht:s.tables.length≤9*n*n) :
    classTargetsFee21 s≤10^35*(classTargetsProgram21.length+1)*(n+10)^16 := by
  let P:=classTargetsProgram21
  have r:=Arithmetic.rangeTime_bound P n
  have t:=ternaryTime_polynomial15 P n
  have formula:classTargetsFee21 s=
      2*Arithmetic.rangeTime P n+
      (6200002000*(P.length+1)*(n+3)^3*(s.tables.length+1)+13*P.length+42833)*(5*n+1)+
      (ternaryTime15 P n+(100001000*(P.length+1)*(n+3)^3*(s.tables.length+1)+5*P.length+120)*(5*n+1)+6*P.length+200)*(5*n+1)+5*P.length+300 := by
    simp only [classTargetsFee21,commonEnumerationFee21,commonFilterFee21,commonHeadFee21,commonClassFee21,
      classAdjFee21,classPreferredFee21,classRelationFee21,classTargetsFilterFee21,classTargetHeadFee21,
      classAdjFilterFee21,classAdjHeadFee21,loopFactor,paletteTariff20]
    dsimp only [P]
    ring
  rw [formula]
  calc
    _≤2*((n+1)^2*(3*P.length+50+2*Arithmetic.scalarCeiling n))+
      (6200002000*(P.length+1)*(n+3)^3*(9*n*n+1)+13*P.length+42833)*(5*n+1)+
      (1000000*(P.length+1)*(n+5)^5+(100001000*(P.length+1)*(n+3)^3*(9*n*n+1)+5*P.length+120)*(5*n+1)+6*P.length+200)*(5*n+1)+5*P.length+300 := by gcongr
    _≤10^35*(P.length+1)*(n+10)^16 := by
      unfold Arithmetic.scalarCeiling
      generalize P.length=L
      ring_nf
      omega

end SmallDiameterColoring.D3C65.Gain.Physical21
