import SmallDiameterColoring.C65GainPathFinder21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def pathFinderEnvelope21 (P z : Nat) : Nat :=
  z^2*(3*P+50+2*(1+(4*z)^3))+
    (1000000*(P+1)*z^5+
      ((P+1)*(10^30*(P+1)*z^14)+(P+20+(1+(4*z)^3))*z+2*P+100)+
      (1+z^3)+2*P+100+4*P+100)*(6*z)+2*P+100

private theorem path_finder_envelope_algebra21 (P z : Nat) :
    pathFinderEnvelope21 P (z+1)≤10^40*(P+1)^2*(z+1)^18 := by
  unfold pathFinderEnvelope21
  ring_nf
  omega

theorem path_find_polynomial21 {n : Nat} (s : Flat19 n) (E : Nat) (hl:s.domains.length≤3*n) :
    pathFindFee21 s E≤10^40*(pathFindProgram21.length+1)^2*(n+E.size+10)^18 := by
  let p:=pathFindProgram21
  have target:=gain_path_targets_polynomial21 s hl
  have plen:pathTargetsProgram21.length≤p.length := by simp [p,pathFindProgram21]
  have targets:gainPathTargetsFee21 s≤10^30*(p.length+1)*(n+10)^14 := by
    exact target.trans (by gcongr)
  have range:=Arithmetic.rangeTime_bound p n
  have tern:=ternaryTime_polynomial15 p n
  let z:=n+E.size+10
  unfold pathFindFee21 pathEligibleFilterFee21 pathEligibleFee21 pathCountFee21 loopFactor
  change Arithmetic.rangeTime p n+
    (ternaryTime15 p n+((p.length+1)*gainPathTargetsFee21 s+lengthFactor p n*(n+1)+2*p.length+100)+
      thresholdTariff15 n E+2*p.length+100+4*p.length+100)*(5*n+1)+2*p.length+100≤_
  calc
    _≤(n+1)^2*(3*p.length+50+2*Arithmetic.scalarCeiling n)+
      (1000000*(p.length+1)*(n+5)^5+
        ((p.length+1)*(10^30*(p.length+1)*(n+10)^14)+lengthFactor p n*(n+1)+2*p.length+100)+
        thresholdTariff15 n E+2*p.length+100+4*p.length+100)*(5*n+1)+2*p.length+100 := by gcongr
    _≤pathFinderEnvelope21 p.length z := by
      unfold pathFinderEnvelope21
      unfold lengthFactor Arithmetic.scalarCeiling thresholdTariff15
      gcongr <;> dsimp only [z] <;> omega
    _≤10^40*(pathFindProgram21.length+1)^2*(n+E.size+10)^18 := by
      change pathFinderEnvelope21 p.length z≤10^40*(p.length+1)^2*z^18
      have hz:z=(n+E.size+9)+1 := by rfl
      rw [hz]
      exact path_finder_envelope_algebra21 p.length _

end SmallDiameterColoring.D3C65.Gain.Physical21
