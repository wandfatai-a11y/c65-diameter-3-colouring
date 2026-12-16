import SmallDiameterColoring.C65OrdinaryThresholds20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec Parameters18 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Parameters SamplingCost19
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem prime_value_generic_execution20 (P : Program)
    (h100 : lookup P 100=some appendBody) (h101 : lookup P 101=some rangeBody)
    (h110 : lookup P 110=some trialsBody) (h111 : lookup P 111=some trialPrimeBody)
    (h112 : lookup P 112=some findPrimeBody) (m : Nat) :
    BoundedRun P [.nat m] primeValueBody19 (.nat (primeValue18 m)) (strictPrimeBudget19 P m+6) := by
  obtain ⟨t,run,bound⟩ := strict_prime_execution19 P h100 h101 h110 h111 h112 m
  exact ⟨_,Eval.letE run (option_zero_execution19 P (strictPrimeC17 m).1 [.nat m]),by omega⟩

def primeExpr20 : Expr := .call 9335 [.var 0]
def primeTime20 (P : Program) (m : Nat) : Nat := strictPrimeBudget19 P m+P.length+10

theorem prime_execution20 (P : Program)
    (h100 : lookup P 100=some appendBody) (h101 : lookup P 101=some rangeBody)
    (h110 : lookup P 110=some trialsBody) (h111 : lookup P 111=some trialPrimeBody)
    (h112 : lookup P 112=some findPrimeBody) (h9335 : lookup P 9335=some primeValueBody19) (m : Nat) :
    BoundedRun P [.nat m] primeExpr20 (.nat (primeValue18 m)) (primeTime20 P m) := by
  have input : BoundedRun P [Value.nat m] (.var 0) (.nat m) 1 := ⟨_,Eval.var rfl,by omega⟩
  convert number_call_run20 P _ 9335 primeValueBody19 _ _ _ _ _ h9335 input
    (prime_value_generic_execution20 P h100 h101 h110 h111 h112 m) using 1 <;>
    simp only [primeExpr20,primeTime20] <;> ring

def cutoffExpr20 : Expr := .bin .div (.bin .mul primeExpr20 qExpr20) (.bin .mul (.lit 8) (.var 0))
def cutoffTime20 (P : Program) (m : Nat) : Nat :=
  primeTime20 P m+qTime20 P m+scalarCost .mul (primeValue18 m) (q18 m)+
    (8:Nat).size+1+1+scalarCost .mul 8 m+scalarCost .div (primeValue18 m*q18 m) (8*m)

theorem cutoff_eq20 (m : Nat) : cutoff18 m=primeValue18 m*q18 m/(8*m) := rfl

attribute [local irreducible] primeValue18 q18 ell18 strictPrimeBudget19 sqrtLoopTime20

theorem cutoff_execution20 (P : Program) (logCode : lookup P 104=some logBody)
    (sqrtCode : lookup P 9333=some sqrtLoopBody20) (sqrtEntry : lookup P 9334=some sqrtBody20)
    (h100 : lookup P 100=some appendBody) (h101 : lookup P 101=some rangeBody)
    (h110 : lookup P 110=some trialsBody) (h111 : lookup P 111=some trialPrimeBody)
    (h112 : lookup P 112=some findPrimeBody) (h9335 : lookup P 9335=some primeValueBody19) (m : Nat) :
    BoundedRun P [.nat m] cutoffExpr20 (.nat (cutoff18 m)) (cutoffTime20 P m) := by
  rw [cutoff_eq20]
  have product := number_bin_run20 P _ .mul _ _ _ _ _ _
    (prime_execution20 P h100 h101 h110 h111 h112 h9335 m) (q_execution20 P logCode sqrtCode sqrtEntry m)
  have eight : BoundedRun P [Value.nat m] (.lit 8) (.nat 8) ((8:Nat).size+1) := ⟨_,Eval.lit _ _,by omega⟩
  have input : BoundedRun P [Value.nat m] (.var 0) (.nat m) 1 := ⟨_,Eval.var rfl,by omega⟩
  have denominator := number_bin_run20 P _ .mul _ _ _ _ _ _ eight input
  simpa only [cutoffExpr20,cutoffTime20,evalOp,Nat.add_assoc] using
    number_bin_run20 P _ .div _ _ _ _ _ _ product denominator

def largeExpr20 : Expr := .bin .lt qExpr20 (.bin .div (.var 0) (.lit 10))
def largeTime20 (P : Program) (m : Nat) : Nat :=
  qTime20 P m+1+(10:Nat).size+1+scalarCost .div m 10+scalarCost .lt (q18 m) (m/10)

theorem large_execution20 (P : Program) (logCode : lookup P 104=some logBody)
    (sqrtCode : lookup P 9333=some sqrtLoopBody20) (sqrtEntry : lookup P 9334=some sqrtBody20) (m : Nat) :
    BoundedRun P [.nat m] largeExpr20 (boolVal (largeCheck18 m)) (largeTime20 P m) := by
  have ten : BoundedRun P [Value.nat m] (.lit 10) (.nat 10) ((10:Nat).size+1) := ⟨_,Eval.lit _ _,by omega⟩
  have input : BoundedRun P [Value.nat m] (.var 0) (.nat m) 1 := ⟨_,Eval.var rfl,by omega⟩
  have division := number_bin_run20 P _ .div _ _ _ _ _ _ input ten
  convert number_bin_run20 P _ .lt _ _ _ _ _ _ (q_execution20 P logCode sqrtCode sqrtEntry m) division using 1 <;>
    simp [largeExpr20,largeTime20,evalOp,largeCheck18,boolVal,Nat.add_assoc]

end SmallDiameterColoring.D3C65.Ordinary20
