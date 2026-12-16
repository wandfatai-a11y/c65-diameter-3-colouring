import SmallDiameterColoring.C65GainClassRuleEnumeration21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open GeometryRAM20 SamplingCost19 SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem class_rules_length21 (n : Nat) : (classRules21 n).length=6*n*n := by
  simp only [classRules21,List.length_flatMap,List.length_map,show palettes18.length=6 from rfl]
  simp
  ring

theorem class_rules_polynomial21 (p : Program) (n : Nat) :
    classRulesFee21 p n≤10^20*(p.length+1)*(n+10)^8 := by
  have range:=Arithmetic.rangeTime_bound p n
  unfold classRulesFee21
  calc
    _≤(n+1)^2*(3*p.length+50+2*Arithmetic.scalarCeiling n)+pairFactor20 p*pairsBudget19 n+
      loopFactor p 200*(10*n*n+1)+4*p.length+100 := by gcongr
    _≤10^20*(p.length+1)*(n+10)^8 := by
      unfold pairFactor20 pairRowFactor20 loopFactor pairsBudget19 rangeBudget19 Arithmetic.scalarCeiling
      generalize p.length=P
      ring_nf
      omega

end SmallDiameterColoring.D3C65.Gain.Physical21
