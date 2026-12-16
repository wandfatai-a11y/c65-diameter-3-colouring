import SmallDiameterColoring.FullFamilyTopCode15
import SmallDiameterColoring.PreparedFamilyProgram15

namespace SmallDiameterColoring.SIM14.Family15
open Arithmetic Parameters Propagation

-- Only availability of explicit code; no execution or source result is a
-- field of this record. Every field must reduce to rfl in a concrete table.
structure FullFamilyCode15 (P : Program) extends PreparedFamilyCode P : Prop where
  leafCode : SAT.LeafCode15 P
  h102 : lookup P 102=some cubeScanBody
  h103 : lookup P 103=some cubeCeilBody
  h106 : lookup P 106=some rBody
  h107 : lookup P 107=some dBody

def fullFamilyFactor15 (P : Program) (n : Nat) : Nat :=
  SAT.ternaryVerticesFactor15 P n+1000000*(P.length+1)*(n+5)^5+
    (cubeBudget P n+P.length+4)+
    (cubeBudget P (n^2)+(2+2*(1+scalarCeiling ((n+1)^2)))+P.length+3)+
    doubleSeedsFactor P (2*n+2)+
    preparedFamilyFactor P n (n^2) n (2*n+2)
      (samplingArithmeticCap15 n (2*n+2)) (samplingArithmeticCap15 n (2*n+2))+
    1000+100*P.length+10*scalarCeiling (samplingArithmeticCap15 n (2*n+2))

theorem rangeTime_mono15 (P : Program) (a b : Nat) (h : a ≤ b) : rangeTime P a ≤ rangeTime P b := by
  induction b generalizing a with
  | zero =>
    have hz : a=0 := by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases hab : a ≤ b
    · exact (ih a hab).trans (by rw [rangeTime]; omega)
    · have he : a=b+1 := by omega
      subst a
      exact le_rfl

theorem doubleSeedsFactor_mono15 (P : Program) (a b : Nat) (h : a ≤ b) :
    doubleSeedsFactor P a ≤ doubleSeedsFactor P b := by
  have hr := rangeTime_mono15 P a b h
  unfold doubleSeedsFactor seedsFactor
  omega

theorem samplingArithmeticCap_mono15 (n a b : Nat) (h : a ≤ b) :
    samplingArithmeticCap15 n a ≤ samplingArithmeticCap15 n b := by
  unfold samplingArithmeticCap15
  have hm := Nat.mul_le_mul_right ((n+1)^2) (Nat.mul_le_mul_left 4096 (show a+1 ≤ b+1 by omega))
  omega

theorem cutoff_value_bound15 (n p r m : Nat) (hr : r ≤ n^2) (hm : m ≤ n) :
    Sampling.ceilDiv (p*4096*r) m ≤ samplingArithmeticCap15 n p := by
  have hprod : p*4096*r ≤ 4096*(p+1)*(n+1)^2 := by
    have hh := Nat.mul_le_mul (show p ≤ p+1 by omega) (show r ≤ (n+1)^2 by nlinarith)
    nlinarith
  have hd := Nat.div_le_self (p*4096*r+m-1) m
  unfold Sampling.ceilDiv samplingArithmeticCap15
  omega

end SmallDiameterColoring.SIM14.Family15
