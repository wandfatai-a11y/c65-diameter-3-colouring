import SmallDiameterColoring.C65GainPathEnumeration21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem path_enumeration_polynomial21 (p : Program) (n L : Nat) (hL:L≤3*n) :
    pathEnumerationTime21 p n L≤10^25*(p.length+1)*(n+10)^14 := by
  have w:=witnessTime_polynomial15 p n
  have h:=hit3_time_polynomial20 p n L hL
  have r:=Arithmetic.rangeTime_bound p n
  have formula:pathEnumerationTime21 p n L=Arithmetic.rangeTime p n+
      (witnessTime15 p n+3*hit3Time20 p n L+10*p.length+334)*(5*n+1)+2*p.length+100 := by
    unfold pathEnumerationTime21 pathFilterTime21 pathEitherTime21 dest3Time20 loopFactor
    ring
  rw [formula]
  calc
    _≤(n+1)^2*(3*p.length+50+2*Arithmetic.scalarCeiling n)+
      (10000000*(p.length+1)*(n+5)^8+3*(1000000000000000*(p.length+1)*(n+5)^10)+10*p.length+334)*(5*n+1)+2*p.length+100 := by gcongr
    _≤10^25*(p.length+1)*(n+10)^14 := by
      unfold Arithmetic.scalarCeiling
      generalize p.length=P
      ring_nf
      omega

theorem gain_path_targets_polynomial21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n) :
    gainPathTargetsFee21 s≤10^30*(pathTargetsProgram21.length+1)*(n+10)^14 := by
  have paid:=path_enumeration_polynomial21 pathTargetsProgram21 n s.domains.length hl
  calc
    _≤(pathTargetsProgram21.length+1)*1000000000000000*(n+3)^8+
      10^25*(pathTargetsProgram21.length+1)*(n+10)^14+2*pathTargetsProgram21.length+100 := by
        unfold gainPathTargetsFee21
        omega
    _≤10^30*(pathTargetsProgram21.length+1)*(n+10)^14 := by
      generalize pathTargetsProgram21.length=P
      ring_nf
      omega

end SmallDiameterColoring.D3C65.Gain.Physical21
