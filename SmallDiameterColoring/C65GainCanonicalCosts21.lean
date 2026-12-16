import SmallDiameterColoring.C65GainCanonicalDomains21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Catalog20 SIM14.Family15 Physical20
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem canonical_domains_fee_polynomial21 (n L : Nat) (cap : L≤3*n) :
    canonicalDomainsFee21 n L≤10^30*(canonicalDomainsProgram21.length+atomsProgram20.length+1)^4*(n+10)^12 := by
  have mono:canonicalDomainsFee21 n L≤canonicalDomainsFee21 n (3*n) := by
    unfold canonicalDomainsFee21 canonicalMemberFactor21 loopFactor
    gcongr
  apply mono.trans
  have range:=rangeTime_bound atomsProgram20 n
  have cross:=Nat.mul_le_mul_left (canonicalDomainsProgram21.length+1) range
  simp only [canonicalDomainsFee21,canonicalMemberFactor21,atomsTime20,loopFactor,memFactor,eqBudget,scalarCeiling]
  simp only [scalarCeiling] at cross
  generalize canonicalDomainsProgram21.length=C at cross ⊢
  generalize atomsProgram20.length=A at cross ⊢
  ring_nf at cross ⊢
  omega

end SmallDiameterColoring.D3C65.Gain.Control21
