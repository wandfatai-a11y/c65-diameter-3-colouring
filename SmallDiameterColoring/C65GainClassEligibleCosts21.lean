import SmallDiameterColoring.C65GainClassEligible21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem class_count_polynomial21 {n : Nat} (s : Flat19 n) (ht:s.tables.length≤9*n*n) :
    classCountFee21 s≤10^40*(classEligibleProgram21.length+1)^2*(n+10)^18 := by
  let P:=classEligibleProgram21
  have raw:=class_targets_polynomial21 s ht
  have len:classTargetsProgram21.length+1≤P.length+1 := by
    dsimp only [P,classEligibleProgram21,classEligibleEntries21]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have targets:classTargetsFee21 s≤10^35*(P.length+1)*(n+10)^16 :=
    raw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ len))
  unfold classCountFee21 lengthFactor
  calc
    _≤(P.length+1)*(10^35*(P.length+1)*(n+10)^16)+
      (P.length+20+Arithmetic.scalarCeiling n)*(n+1)+2*P.length+100 := by gcongr
    _≤10^40*(P.length+1)^2*(n+10)^18 := by
      unfold Arithmetic.scalarCeiling
      generalize P.length=L
      ring_nf
      omega

theorem class_eligible_polynomial21 {n : Nat} (s : Flat19 n) (ht:s.tables.length≤9*n*n) (E : Nat) :
    classEligibleFee21 s E≤10^45*(classEligibleProgram21.length+1)^2*(n+E.size+10)^20 := by
  let P:=classEligibleProgram21
  let z:=n+E.size
  have tern:=ternaryTime_polynomial15 P n
  have count:=class_count_polynomial21 s ht
  have nz:n≤z := by dsimp only [z];omega
  have ternZ:ternaryTime15 P n≤1000000*(P.length+1)*(z+5)^5 := by
    apply tern.trans
    gcongr
  have countZ:classCountFee21 s≤10^40*(P.length+1)^2*(z+10)^18 := by
    apply count.trans
    gcongr
  have scalarZ:=Arithmetic.scalarCeiling_mono (n+3) (z+3) (by omega)
  have thresholdZ:thresholdTariff15 n E≤1+(z+3)^3 := by
    unfold thresholdTariff15
    have eq:E.size+n+3=z+3 := by dsimp only [z];omega
    rw [eq]
  change classEligibleFee21 s E≤10^45*(P.length+1)^2*(z+10)^20
  unfold classEligibleFee21
  calc
    _≤2*(1000000*(P.length+1)*(z+5)^5)+10^40*(P.length+1)^2*(z+10)^18+
      Arithmetic.scalarCeiling (z+3)+(1+(z+3)^3)+3*P.length+300 := by gcongr
    _≤10^45*(P.length+1)^2*(z+10)^20 := by
      unfold Arithmetic.scalarCeiling
      generalize P.length=L
      generalize z=b
      ring_nf
      omega

end SmallDiameterColoring.D3C65.Gain.Physical21
