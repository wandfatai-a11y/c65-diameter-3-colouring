import SmallDiameterColoring.C65OrdinaryComputedBounds20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec Sampling Parameters18 SamplingCost19 SIM14 SIM14.Propagation SIM14.Arithmetic
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem prime_value_upper20 (m : Nat) : primeValue18 m≤2*m := by
  change ((findPrimeC (m+1) (List.range (2*m+1))).1).getD 0≤2*m
  cases found : (findPrimeC (m+1) (List.range (2*m+1))).1 with
  | none => simp
  | some p =>
    have hs := findPrimeC_some (m+1) (List.range (2*m+1)) p found
    have h := List.mem_range.mp hs.1
    simpa only [Option.getD_some] using (show p≤2*m by omega)

def sampleParameterCap20 (m : Nat) : Nat := 1000*(m+20)^4
def sampleParameterFee20 (m : Nat) : Nat := 1+(3*sampleParameterCap20 m+1)^3

attribute [local irreducible] q18 ell18 primeValue18 sqrtLoopTime20 strictPrimeBudget19

theorem sample_parameter_scalar20 (m : Nat) :
    scalarCost .mul (primeValue18 m) (q18 m)≤sampleParameterFee20 m ∧
    scalarCost .mul 8 m≤sampleParameterFee20 m ∧
    scalarCost .div (primeValue18 m*q18 m) (8*m)≤sampleParameterFee20 m ∧
    scalarCost .div m 10≤sampleParameterFee20 m ∧
    scalarCost .lt (q18 m) (m/10)≤sampleParameterFee20 m := by
  have prime := prime_value_upper20 m
  have sizes := parameter_sizes20 m
  have prod := Nat.mul_le_mul prime sizes.2.2.1
  have hp : primeValue18 m≤sampleParameterCap20 m := by unfold sampleParameterCap20;nlinarith
  have hq : q18 m≤sampleParameterCap20 m := by unfold sampleParameterCap20;nlinarith [sizes.2.2.1]
  have hm : m≤sampleParameterCap20 m := by unfold sampleParameterCap20;nlinarith
  have hprod : primeValue18 m*q18 m≤sampleParameterCap20 m := by unfold sampleParameterCap20;nlinarith
  have h8 : 8≤sampleParameterCap20 m := by unfold sampleParameterCap20;nlinarith
  have h10 : 10≤sampleParameterCap20 m := by unfold sampleParameterCap20;nlinarith
  have h8m : 8*m≤sampleParameterCap20 m := by unfold sampleParameterCap20;nlinarith
  have divP := Nat.div_le_self (primeValue18 m*q18 m) (8*m)
  have divM := Nat.div_le_self m 10
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals apply scalarCost_bound <;> (try simp only [evalOp])
  all_goals first | assumption | omega | (split <;> omega)

theorem sample_parameter_fee_polynomial20 (m : Nat) : sampleParameterFee20 m≤1000000000000*(m+20)^12 := by
  have four : 1≤(m+20)^4 := Nat.one_le_pow _ _ (by omega)
  have twelve : 1≤(m+20)^12 := Nat.one_le_pow _ _ (by omega)
  have base : 3*sampleParameterCap20 m+1≤3001*(m+20)^4 := by unfold sampleParameterCap20;omega
  have cube := Nat.pow_le_pow_left base 3
  have expand : (3001*(m+20)^4)^3=3001^3*(m+20)^12 := by rw [mul_pow,←pow_mul]
  unfold sampleParameterFee20
  nlinarith

theorem sampling_parameters_time_polynomial20 (P : Program) (m : Nat) :
    primeTime20 P m≤100000000*(P.length+1)*(m+20)^18 ∧
    cutoffTime20 P m≤10000000000000*(P.length+1)*(m+20)^18 ∧
    largeTime20 P m≤10000000000000*(P.length+1)*(m+20)^18 := by
  let S := (P.length+1)*(m+20)^18
  have positive : 1≤(m+20)^18 := Nat.one_le_pow _ _ (by omega)
  have Spos : 1≤S := by dsimp [S];nlinarith
  have pS : P.length≤S := by have h:=Nat.le_mul_of_pos_right (P.length+1) positive;dsimp [S];omega
  have powers : (m+20)^12≤(m+20)^18 := Nat.pow_le_pow_right (by omega) (by decide)
  have prime : strictPrimeBudget19 P m≤1000000*S := by
    apply (strict_prime_polynomial19 P m).trans
    have power := (Nat.pow_le_pow_left (by omega : m+11≤m+20) 12).trans powers
    simpa only [S,Nat.mul_assoc] using Nat.mul_le_mul_left 1000000 (Nat.mul_le_mul_left (P.length+1) power)
  have root : qTime20 P m≤1000000000000*S := by
    apply (thresholds_time_polynomial20 P m).2.1.trans
    have power := Nat.pow_le_pow_left (by omega : m+10≤m+20) 18
    simpa only [S,Nat.mul_assoc] using Nat.mul_le_mul_left (1000000000000*(P.length+1)) power
  have fee : sampleParameterFee20 m≤1000000000000*S := by
    apply (sample_parameter_fee_polynomial20 m).trans
    have base : (m+20)^12≤S := powers.trans (Nat.le_mul_of_pos_left _ (by omega))
    exact Nat.mul_le_mul_left _ base
  have scalar := sample_parameter_scalar20 m
  have eight : (8:Nat).size≤8 := Nat.size_le.mpr Nat.lt_two_pow_self
  have ten : (10:Nat).size≤10 := Nat.size_le.mpr Nat.lt_two_pow_self
  have primetime : primeTime20 P m≤100000000*S := by unfold primeTime20;omega
  have cutoff : cutoffTime20 P m≤10000000000000*S := by unfold cutoffTime20;omega
  have large : largeTime20 P m≤10000000000000*S := by unfold largeTime20;omega
  simpa only [S,Nat.mul_assoc] using And.intro primetime (And.intro cutoff large)

end SmallDiameterColoring.D3C65.Ordinary20
