import SmallDiameterColoring.C65GainClassFinder21
import SmallDiameterColoring.C65GainClassEligibleCosts21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem class_find_polynomial21 {n : Nat} (s : Flat19 n) (ht:s.tables.length≤9*n*n) (E : Nat) :
    classFindFee21 s E≤10^55*(classFindProgram21.length+1)^3*(n+E.size+10)^24 := by
  let p:=classFindProgram21;let z:=n+E.size
  have nz:n≤z := by dsimp only [z];omega
  have plen:classEligibleProgram21.length≤p.length := by
    dsimp only [p,classFindProgram21]
    simp only [List.length_append]
    omega
  have eligible:=class_eligible_polynomial21 s ht E
  have eZ:classEligibleFee21 s E≤10^45*(p.length+1)^2*(z+10)^20 := by
    apply eligible.trans
    dsimp only [z]
    gcongr
  have rules:=class_rules_polynomial21 p n
  have rZ:classRulesFee21 p n≤10^20*(p.length+1)*(z+10)^8 := by
    apply rules.trans
    gcongr
  have candidates:5*(6*n*n)+1≤30*z*z+1 := by nlinarith
  change classFindFee21 s E≤10^55*(p.length+1)^3*(z+10)^24
  unfold classFindFee21 classFilterFee21 classAdapterFee21 loopFactor
  change classRulesFee21 p n+
    ((p.length+1)*classEligibleFee21 s E+p.length+40+4*p.length+100)*(5*(6*n*n)+1)+2*p.length+100≤_
  calc
    _≤10^20*(p.length+1)*(z+10)^8+
      ((p.length+1)*(10^45*(p.length+1)^2*(z+10)^20)+p.length+40+4*p.length+100)*(30*z*z+1)+2*p.length+100 := by gcongr
    _≤10^55*(p.length+1)^3*(z+10)^24 := by
      generalize p.length=P
      generalize z=b
      ring_nf
      omega

end SmallDiameterColoring.D3C65.Gain.Physical21
