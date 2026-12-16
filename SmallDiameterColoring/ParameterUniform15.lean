import SmallDiameterColoring.ParameterComposition15

namespace SmallDiameterColoring.SIM14.Parameters
open Arithmetic

def ellUniform15 (p : Program) (M : Nat) : Nat :=
  (M+2)*(p.length+30+3*scalarCeiling (M+4))+p.length+2*scalarCeiling (M+5)+30

def powerUniform15 (M : Nat) : Nat := 100+20*(4+scalarCeiling (M^20))
def scalarUniform15 (M : Nat) : Nat := scalarCeiling (M^20+M+5)

-- Every exponent is a fixed numeral. This is an explicit polynomial of degree
-- at most 60 in M, with a coefficient affine in the finite program length.
def parameterUniform15 (p : Program) (M : Nat) : Nat :=
  ellUniform15 p M+100000*(p.length+1)*(M^5+5)^12+
    10*powerUniform15 M+10*scalarUniform15 M+10*p.length+1000

theorem ellBudget_uniform15 (p : Program) (initial M : Nat) (hi : initial ≤ M) :
    ellBudget15 p initial ≤ ellUniform15 p M := by
  have ht := logTime_bound p (initial+1)
  have hmono := scalarCeiling_mono (initial+1+3) (M+4) (by omega)
  have hl := Nat.mul_le_mul (show initial+1+1 ≤ M+2 by omega)
    (show p.length+30+3*scalarCeiling (initial+1+3) ≤ p.length+30+3*scalarCeiling (M+4) by omega)
  have hadd : scalarCost .add initial 1 ≤ scalarCeiling (M+5) := by
    apply scalarCost_bound .add initial 1 (M+7) (by omega) (by omega)
    simp only [evalOp]; omega
  have hlog : scalarCost .add (Nat.log2 (initial+1)) 1 ≤ scalarCeiling (M+5) := by
    have hn := Nat.log2_le_self (initial+1)
    apply scalarCost_bound .add (Nat.log2 (initial+1)) 1 (M+7) (by omega) (by omega)
    simp only [evalOp]; omega
  unfold ellBudget15 ellUniform15
  omega

theorem power_uniform15 (i a M k : Nat) (ha : a ≤ M) (hm : 1 ≤ M) (hi : i ≤ 3) (hk : k ≤ 20) :
    powTime i a k ≤ powerUniform15 M := by
  have hb := powTime_bound i a M k ha hm
  have hp := Nat.pow_le_pow_right hm hk
  have hs := scalarCeiling_mono (M^k) (M^20) hp
  have hmul := Nat.mul_le_mul hk (show i+1+scalarCeiling (M^k) ≤ 4+scalarCeiling (M^20) by omega)
  unfold powerUniform15
  omega

theorem parameter_operations_uniform15 (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (hs : lookup p cubeScanLabel=some cubeScanBody) (hc : lookup p cubeCeilLabel=some cubeCeilBody)
    (hl : lookup p logLabel=some logBody) (he : lookup p ellLabel=some ellBody)
    (initial measure absolute M : Nat) (hI : initial+2 ≤ M) (hM : measure ≤ M) (hA : absolute ≤ M) :
    ∃ tr td te tc,
      Eval p [.nat measure] rBody (.nat (D2.RC measure).1) tr ∧
      Eval p [.nat measure] dBody (.nat (D2.DC measure).1) td ∧
      Eval p [.nat initial,.nat measure] eBody (.nat (D2.EC initial measure).1) te ∧
      Eval p [.nat initial,.nat absolute] cutoffBody (.nat (D2.smallCutoffC initial absolute).1) tc ∧
      tr+td+te+tc ≤ 4*parameterUniform15 p M := by
  have hm : 1 ≤ M := by omega
  have hell : D2.ell initial ≤ M := (D2.ell_le_initial09 initial).trans hI
  have hM5 : M ≤ M^5 := Nat.le_pow (by decide)
  have h25 : M^2 ≤ M^5 := Nat.pow_le_pow_right hm (by decide)
  have h520 : M^5 ≤ M^20 := Nat.pow_le_pow_right hm (by decide)
  have h35 : M^3 ≤ M^5 := Nat.pow_le_pow_right hm (by decide)
  have targetE : (D2.ell initial)^3*measure^2 ≤ M^5 := by
    have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hell 3) (Nat.pow_le_pow_left hM 2)
    convert hh using 1 <;> ring
  have targetD : measure^2 ≤ M^5 := (Nat.pow_le_pow_left hM 2).trans h25
  have cbR := (cubeBudget_mono p measure (M^5) (hM.trans hM5)).trans (cubeBudget_polynomial p (M^5))
  have cbD := (cubeBudget_mono p (measure^2) (M^5) targetD).trans (cubeBudget_polynomial p (M^5))
  have cbE := (cubeBudget_mono p ((D2.ell initial)^3*measure^2) (M^5) targetE).trans (cubeBudget_polynomial p (M^5))
  have eb := ellBudget_uniform15 p initial M (by omega)
  have powD := power_uniform15 0 measure M 2 hM hm (by decide) (by decide)
  have powE1 := power_uniform15 0 (D2.ell initial) M 3 hell hm (by decide) (by decide)
  have powE2 := power_uniform15 2 measure M 2 hM hm (by decide) (by decide)
  have powC := power_uniform15 0 (D2.ell initial) M 20 hell hm (by decide) (by decide)
  have mulE : scalarCost .mul ((D2.ell initial)^3) (measure^2) ≤ scalarUniform15 M := by
    unfold scalarUniform15
    apply scalarCost_bound .mul ((D2.ell initial)^3) (measure^2) ((M^20+M+5)+2)
    · have hh := (Nat.pow_le_pow_left hell 3).trans (h35.trans h520); omega
    · have hh := targetD.trans h520; omega
    · simp only [evalOp]; exact (targetE.trans h520).trans (by omega)
  have cmpC : scalarCost .le absolute ((D2.ell initial)^20) ≤ scalarUniform15 M := by
    unfold scalarUniform15
    apply scalarCost_bound .le absolute ((D2.ell initial)^20) ((M^20+M+5)+2) (by omega)
    · have hh := Nat.pow_le_pow_left hell 20; omega
    · simp only [evalOp]; split <;> omega
  obtain ⟨tr,er,br⟩ := r_body_execution p ha hr hs hc measure
  obtain ⟨td,ed,bd⟩ := d_body_execution p ha hr hs hc measure
  obtain ⟨te,ee,be⟩ := e_body_execution p ha hr hs hc hl he initial measure
  obtain ⟨tc,ec,bc⟩ := cutoff_body_execution p hl he initial absolute
  refine ⟨tr,td,te,tc,er,ed,ee,ec,?_⟩
  unfold parameterUniform15
  omega

end SmallDiameterColoring.SIM14.Parameters
