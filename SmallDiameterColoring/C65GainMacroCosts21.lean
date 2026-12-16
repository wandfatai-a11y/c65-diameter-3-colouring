import SmallDiameterColoring.C65GainMacroExecution21
import SmallDiameterColoring.C65GainMacroPostCosts21
import SmallDiameterColoring.C65GainCanonicalCosts21
import SmallDiameterColoring.C65GainSamplingTotal21
import SmallDiameterColoring.C65OrdinarySamplingBounds20

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Catalog20 SIM14.Family15
open Physical19 Physical20 SamplingRAM21 SamplingRAM20 SamplingCost19 Ordinary20 Parameters18
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

attribute [local irreducible] canonicalDomainsProgram21 atomsProgram20 sampleForestGainProgram21 macroPostProgram21

def macroEntryCoefficient21 (P : Program) : Nat :=
  (P.length+1)*(10^30*(canonicalDomainsProgram21.length+atomsProgram20.length+1)^4)+
    (P.length+1)*10^15+10^6*(P.length+1)+10^8*(P.length+1)+10^13*(P.length+1)+
    (P.length+1)*gainSamplerPolynomialCoefficient21 sampleForestGainProgram21+
    (P.length+1)*macroPostCoefficient21 macroPostProgram21+7*P.length+200

/-- The complete actual macro tariff is polynomial in the vertex bound and
quartic in all visits, including rejected roots and discarded attempts. -/
theorem macro_entry_fee_polynomial21 {n : Nat} (P : Program) (s : Flat19 n)
    (cap : CanonicalFlat21 s) (large : largeCheck18 (mu s.domains)=true) :
    macroEntryFee21 P s large≤macroEntryCoefficient21 P*(n+100)^170*
      (macroPhysicalVisits21 (macroForest21 s large)+1)^4 := by
  let m:=mu s.domains
  let Z:=(n+100)^170
  let V:=macroPhysicalVisits21 (macroForest21 s large)
  let W:=(V+1)^4
  have zp:1≤Z:=Nat.one_le_pow _ _ (by omega)
  have vp:1≤V+1:=by omega
  have vw:V+1≤W:=Nat.le_self_pow (by decide : (4:Nat)≠0) _
  have wp:1≤W:=vp.trans vw
  have mn:m≤n:=D2.mu_le_vertices s.domains
  have promote (k a : Nat) (hk:k≤170) (ha:a≤100) : (n+a)^k≤Z :=
    (Nat.pow_le_pow_left (by omega : n+a≤n+100) k).trans
      (Nat.pow_le_pow_right (by omega) hk)
  have canon0:=canonical_domains_fee_polynomial21 n s.domains.length cap.1
  have canon:canonicalDomainsFee21 n s.domains.length≤
      (10^30*(canonicalDomainsProgram21.length+atomsProgram20.length+1)^4)*Z*W := by
    have a:=canon0.trans (Nat.mul_le_mul_left _ (promote 12 10 (by decide) (by decide)))
    exact a.trans (Nat.le_mul_of_pos_right _ (by omega))
  have shadow:1000000000000000*(n+3)^8≤10^15*Z*W := by
    have a:=Nat.mul_le_mul_left (10^15) (promote 8 3 (by decide) (by decide))
    exact a.trans (Nat.le_mul_of_pos_right _ (by omega))
  have mu0:=muTime_polynomial P n
  have measured:muTime P n≤(10^6*(P.length+1))*Z*W := by
    have a:=mu0.trans (Nat.mul_le_mul_left _ (promote 5 5 (by decide) (by decide)))
    exact a.trans (Nat.le_mul_of_pos_right _ (by omega))
  have parameterPower:(m+20)^18≤Z :=
    (Nat.pow_le_pow_left (by omega : m+20≤n+100) 18).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 18≤170))
  have parameters:=sampling_parameters_time_polynomial20 P m
  have prime0:strictPrimeBudget19 P m+6≤primeTime20 P m:=by unfold primeTime20;omega
  have prime:strictPrimeBudget19 P m+6≤(10^8*(P.length+1))*Z*W := by
    have a:=prime0.trans (parameters.1.trans (Nat.mul_le_mul_left _ parameterPower))
    exact a.trans (Nat.le_mul_of_pos_right _ (by omega))
  have cutoff:cutoffTime20 P m≤(10^13*(P.length+1))*Z*W := by
    have a:=parameters.2.1.trans (Nat.mul_le_mul_left _ parameterPower)
    exact a.trans (Nat.le_mul_of_pos_right _ (by omega))
  have primeBound:primeValue18 m≤2*n:=
    (quantitative18 m large).primeUpper.trans (Nat.mul_le_mul_left 2 mn)
  have cutoffBound:cutoff18 m≤2*n:=(quantitative18 m large).cutoffBound.trans primeBound
  have sampled:=sample_gain_total_polynomial21 sampleForestGainProgram21 (shadowGraph20 s) (canonicalFlat21 s)
    (macroPrimePositive21 s large) (cutoff18 m) (canonical_flat_shape21 s).1 (shadow_edges_length20 s)
    primeBound cutoffBound
  have visits:sampledGainVisits21 (shadowGraph20 s) (canonicalFlat21 s)
      (macroPrimePositive21 s large) (cutoff18 m)=V:=rfl
  rw [visits] at sampled
  have sample:sampleForestGainPrice21 sampleForestGainProgram21 (shadowGraph20 s) (canonicalFlat21 s)
      (macroPrimePositive21 s large) (cutoff18 m)≤
      gainSamplerPolynomialCoefficient21 sampleForestGainProgram21*Z*W :=
    sampled.trans (Nat.mul_le_mul_left _ vw)
  have post0:=macro_post_fee_polynomial21 macroPostProgram21 (macroForest21 s large)
  have post:macroPostFee21 macroPostProgram21 (macroForest21 s large)≤
      macroPostCoefficient21 macroPostProgram21*Z*W := by
    exact post0.trans (Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right _ (by omega)))
  have c:=Nat.mul_le_mul_left (P.length+1) canon
  have sPaid:=Nat.mul_le_mul_left (P.length+1) shadow
  have f:=Nat.mul_le_mul_left (P.length+1) sample
  have x:=Nat.mul_le_mul_left (P.length+1) post
  have fixed:7*P.length+200≤(7*P.length+200)*Z*W :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  change _≤macroEntryCoefficient21 P*Z*W
  have sum:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c sPaid) measured) prime) cutoff) f) x) fixed
  calc
    macroEntryFee21 P s large=
      (P.length+1)*canonicalDomainsFee21 n s.domains.length+
      (P.length+1)*(1000000000000000*(n+3)^8)+muTime P n+
      (strictPrimeBudget19 P m+6)+cutoffTime20 P m+
      (P.length+1)*sampleForestGainPrice21 sampleForestGainProgram21 (shadowGraph20 s) (canonicalFlat21 s)
        (macroPrimePositive21 s large) (cutoff18 m)+
      (P.length+1)*macroPostFee21 macroPostProgram21 (macroForest21 s large)+(7*P.length+200) := by
        unfold macroEntryFee21;dsimp only [m];omega
    _≤_ := sum
    _=macroEntryCoefficient21 P*Z*W := by
      unfold macroEntryCoefficient21
      simp only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

end SmallDiameterColoring.D3C65.Gain.Control21
