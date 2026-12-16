import SmallDiameterColoring.PreparedFamilyProgram15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

private theorem reversal_factor_mono (P : Program) (n D D' : Nat) (hD : D.size≤D'.size) :
    Capacity15.reversalFactor15 P n D≤Capacity15.reversalFactor15 P n D' := by
  have hT : thresholdTariff15 n D≤thresholdTariff15 n D' := by
    unfold thresholdTariff15
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 3) 1
  have hPick : Capacity15.pickStep15 P n D≤Capacity15.pickStep15 P n D' := by
    unfold Capacity15.pickStep15; omega
  have hGM := Nat.mul_le_mul_right (n+1) hPick
  have hGreedy : Capacity15.greedyStep15 P n D≤Capacity15.greedyStep15 P n D' := by
    unfold Capacity15.greedyStep15; omega
  have hAM := Nat.mul_le_mul_right (n+1) hGreedy
  have hAssignment : Capacity15.assignmentFactor15 P n D≤Capacity15.assignmentFactor15 P n D' := by
    unfold Capacity15.assignmentFactor15; omega
  have hFlag : Capacity15.reversalFlagFactor15 P n D≤Capacity15.reversalFlagFactor15 P n D' := by
    unfold Capacity15.reversalFlagFactor15; omega
  unfold Capacity15.reversalFactor15 loopFactor
  omega

private theorem sample_factor_mono (P : Program) (n labels p p' cut cut' : Nat)
    (hp : p≤p') (hc : cut.size≤cut'.size) : sampleFactor P n labels p cut≤sampleFactor P n labels p' cut' := by
  have hp2 := Nat.mul_le_mul hp hp
  have hC := scalarCeiling_mono (labels+p*p+p+3) (labels+p'*p'+p'+3) (by omega)
  have hT : thresholdCost p cut≤thresholdCost p' cut' := by
    unfold thresholdCost
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 3) 1
  unfold sampleFactor affineFactor loopFactor
  omega

private theorem accepted_factor_mono (P : Program) (n labels p p' l l' r r' lim lim' : Nat)
    (hp : p≤p') (hl : l.size≤l'.size) (hr : r.size≤r'.size) (hm : lim.size≤lim'.size) :
    acceptedFactor P n labels p l r lim≤acceptedFactor P n labels p' l' r' lim' := by
  have hL := sample_factor_mono P n labels p p' l l' hp hl
  have hR := sample_factor_mono P n labels p p' r r' hp hr
  have hU : sampleUnionFactor P n labels p l r≤sampleUnionFactor P n labels p' l' r' := by
    unfold sampleUnionFactor; omega
  have hT : thresholdCost n lim≤thresholdCost n lim' := by
    unfold thresholdCost
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 3) 1
  unfold acceptedFactor acceptedAdapterFactor loopFactor
  omega

theorem preparedFamilyFactor_mono (P : Program) (n D D' R R' p p' left left' right right' : Nat)
    (hD : D.size≤D'.size) (hR : R≤R') (hp : p≤p')
    (hl : left.size≤left'.size) (hr : right.size≤right'.size) :
    preparedFamilyFactor P n D R p left right≤preparedFamilyFactor P n D' R' p' left' right' := by
  have hlimit : (Sampling.K*R).size≤(Sampling.K*R').size := Nat.size_le_size (Nat.mul_le_mul_left _ hR)
  have hRev := reversal_factor_mono P n D D' hD
  have hInv : inversionFactor P n D ≤ inversionFactor P n D' := by
    unfold inversionFactor inversionRootFactor inversionAdapterFactor loopFactor; omega
  have hAccepted := accepted_factor_mono P n n p p' left left' right right' (Sampling.K*R) (Sampling.K*R') hp hl hr hlimit
  have hRmul := Nat.mul_le_mul_left Sampling.K hR
  have hScalar := scalarCeiling_mono (Sampling.K*R+Sampling.K+R+3) (Sampling.K*R'+Sampling.K+R'+3) (by omega)
  have hSampling : samplingFlatFactor P n R p left right≤samplingFlatFactor P n R' p' left' right' := by
    unfold samplingFlatFactor samplingRootFactor loopFactor
    omega
  unfold preparedFamilyFactor
  omega

theorem preparedFamilyFactor_caps (P : Program) (n D R p pMax left right cap : Nat)
    (hD : D≤n*n) (hR : R≤n) (hp : p≤pMax) (hl : left≤cap) (hr : right≤cap) :
    preparedFamilyFactor P n D R p left right≤preparedFamilyFactor P n (n*n) n pMax cap cap :=
  preparedFamilyFactor_mono P n D (n*n) R n p pMax left cap right cap
    (Nat.size_le_size hD) hR hp (Nat.size_le_size hl) (Nat.size_le_size hr)

def familyArithmeticCap (n p : Nat) := 4096*(p+1)*(n+1)^2+n+4096

-- Explicit ordinary polynomial majorant. Its largest total degree is 25:
-- (plen+1)*(n+5)^16*(n*n+5)^4. All exponents are fixed numerals.
def preparedFamilyPolynomial (plen n p : Nat) : Nat :=
  100000000000000000*(plen+1)*(n+5)^16*(n*n+5)^4+
  1000000000*(plen+1)*(n+5)^8+2000000*(plen+1)*(n+5)^5+
  8*(1+(3*(2*n+2)+1)^3)+16*(1+(3*(n+p*p+p+5)+1)^3)+
  4*(1+(p+familyArithmeticCap n p+3)^3)+2*(1+(3*(n+2)+1)^3)+
  2*(1+(n+Sampling.K*n+3)^3)+
  (1+(3*(Sampling.K*n+Sampling.K+n+5)+1)^3)+Sampling.K+69*plen+2412

theorem preparedFamilyFactor_polynomial (P : Program) (n p : Nat) :
    preparedFamilyFactor P n (n*n) n p (familyArithmeticCap n p) (familyArithmeticCap n p)
      ≤preparedFamilyPolynomial P.length n p := by
  have hrev := Capacity15.reversalFactor_polynomial15 P n (n*n)
  have hsquare : (n*n).size≤n*n := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n*n))
  have hRev : Capacity15.reversalFactor15 P n (n*n)≤
      100000000000000000*(P.length+1)*(n+5)^16*(n*n+5)^4 := hrev.trans (by gcongr)
  have hAnchor := Capacity15.anchorFactor_polynomial15 P n
  have hUnion := unionFactor_polynomial P n
  have hCapSize : (familyArithmeticCap n p).size≤familyArithmeticCap n p := Nat.size_le.mpr (Nat.lt_two_pow_self (n := familyArithmeticCap n p))
  have hLimitSize : (Sampling.K*n).size≤Sampling.K*n := Nat.size_le.mpr (Nat.lt_two_pow_self (n := Sampling.K*n))
  have hKSize : Sampling.K.size≤Sampling.K := Nat.size_le.mpr (Nat.lt_two_pow_self (n := Sampling.K))
  have hCut : thresholdCost p (familyArithmeticCap n p)≤1+(p+familyArithmeticCap n p+3)^3 := by
    unfold thresholdCost; gcongr
  have hLimit : thresholdCost n (Sampling.K*n)≤1+(n+Sampling.K*n+3)^3 := by
    unfold thresholdCost; gcongr
  unfold preparedFamilyFactor inversionFactor inversionRootFactor inversionAdapterFactor
    samplingFlatFactor samplingRootFactor acceptedFactor acceptedAdapterFactor sampleUnionFactor
    sampleFactor affineFactor idxFactor loopFactor lengthFactor scalarCeiling preparedFamilyPolynomial
  nlinarith

set_option maxHeartbeats 5000000 in
theorem preparedFamilyPolynomial_uniform (P : Program) (n : Nat) :
    preparedFamilyPolynomial P.length n (2*n+2)≤1000000000000000000000000000000*(P.length+1)*(n+5)^32 := by
  unfold preparedFamilyPolynomial familyArithmeticCap Sampling.K Sampling.a
  ring_nf
  omega

theorem preparedFamilyFactor_uniform (P : Program) (n D R p left right : Nat)
    (hD : D≤n*n) (hR : R≤n) (hp : p≤2*n+2)
    (hl : left≤familyArithmeticCap n (2*n+2)) (hr : right≤familyArithmeticCap n (2*n+2)) :
    preparedFamilyFactor P n D R p left right≤1000000000000000000000000000000*(P.length+1)*(n+5)^32 :=
  (preparedFamilyFactor_caps P n D R p (2*n+2) left right (familyArithmeticCap n (2*n+2)) hD hR hp hl hr).trans
    ((preparedFamilyFactor_polynomial P n (2*n+2)).trans (preparedFamilyPolynomial_uniform P n))

end SmallDiameterColoring.SIM14.Family15
