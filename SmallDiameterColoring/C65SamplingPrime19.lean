import SmallDiameterColoring.C65Quantitative18
import SmallDiameterColoring.D2Catalog15

namespace SmallDiameterColoring.D3C65.SamplingCost19
open SIM14 SIM14.Arithmetic SIM14.Parameters
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- The strict supplier actually used by C65: threshold m+1, candidates 0..2m. -/
def strictPrimeBody19 : Expr :=
  .letE (.bin .add (.var 0) (.lit 1))
    (.letE (.call rangeLabel [.bin .add (.bin .mul (.lit 2) (.var 1)) (.lit 1)])
      (.call 112 [.var 1,.var 0]))

def strictPrimeBudget19 (p : Program) (m : Nat) : Nat :=
  (2*m+2)^2*(3*p.length+50+2*scalarCeiling (2*m+1))+
    (2*m+2)*findPrimeFactor15 p (m+1) (2*m)+2*p.length+3*scalarCeiling (4*m+6)+40

theorem strict_prime_execution19 (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (ht : lookup p 110=some trialsBody) (hp : lookup p 111=some trialPrimeBody)
    (hf : lookup p 112=some findPrimeBody) (m : Nat) :
    ∃t,Eval p [.nat m] strictPrimeBody19 (optionNatVal (strictPrimeC17 m).1) t ∧
      t≤strictPrimeBudget19 p m := by
  obtain ⟨tf,find,bound⟩ := findPrime_body_execution p ha hr ht hp hf (m+1) (2*m)
    (List.range (2*m+1)) (by intro q hq; have:=List.mem_range.mp hq; omega)
  have lower : Eval p [.nat m] (.bin .add (.var 0) (.lit 1)) (.nat (m+1))
      (3+scalarCost .add m 1) := by
    simpa only [Nat.size_one,evalOp] using Eval.bin BinOp.add
      (Eval.var (p:=p) (rfl : ([Value.nat m] : List Value)[0]?=some (.nat m)))
      (Eval.lit (p:=p) [.nat m] 1)
  have twoSize : (2:Nat).size=2 := by simpa using Nat.size_pow (n:=1)
  have mul : Eval p [.nat (m+1),.nat m] (.bin .mul (.lit 2) (.var 1)) (.nat (2*m))
      (5+scalarCost .mul 2 m) := by
    simpa only [twoSize] using Eval.bin BinOp.mul (Eval.lit (p:=p) [.nat (m+1),.nat m] 2) (Eval.var rfl)
  have upper : Eval p [.nat (m+1),.nat m] (.bin .add (.bin .mul (.lit 2) (.var 1)) (.lit 1))
      (.nat (2*m+1)) (7+scalarCost .mul 2 m+scalarCost .add (2*m) 1) := by
    convert Eval.bin BinOp.add mul (Eval.lit (p:=p) [.nat (m+1),.nat m] 1) using 1 <;>
      simp only [Nat.size_one,evalOp] <;> omega
  have rangeArgs := Evals.cons upper (Evals.nil _)
  have rangeRun := Eval.call rangeArgs hr (range_body_execution p ha hr (2*m+1))
  have findArgs : Evals p [listVal ((List.range (2*m+1)).map Value.nat),.nat (m+1),.nat m]
      [.var 1,.var 0] [.nat (m+1),listVal ((List.range (2*m+1)).map Value.nat)] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have result := Eval.letE lower (Eval.letE rangeRun (Eval.call findArgs hf find))
  let time := rangeTime p (2*m+1)+tf+2*p.length+22+
    scalarCost .add m 1+scalarCost .mul 2 m+scalarCost .add (2*m) 1
  refine ⟨time,?_,?_⟩
  · convert result using 1 <;> (try rfl) <;> simp only [strictPrimeBody19,strictPrimeC17,time] <;> ring
  · have rangeBound := rangeTime_bound p (2*m+1)
    have a : scalarCost .add m 1≤scalarCeiling (4*m+6) := by
      apply scalarCost_bound .add m 1 (4*m+8) <;> (try simp only [evalOp]) <;> omega
    have b : scalarCost .mul 2 m≤scalarCeiling (4*m+6) := by
      apply scalarCost_bound .mul 2 m (4*m+8) <;> (try simp only [evalOp]) <;> omega
    have c : scalarCost .add (2*m) 1≤scalarCeiling (4*m+6) := by
      apply scalarCost_bound .add (2*m) 1 (4*m+8) <;> (try simp only [evalOp]) <;> omega
    simp only [List.length_range,show 2*m+1+1=2*m+2 by omega] at bound
    simp only [show 2*m+1+1=2*m+2 by omega] at rangeBound
    dsimp only [time,strictPrimeBudget19]
    omega

theorem find_factor_mono19 (p : Program) {a b c d : Nat} (hab : a≤b) (hcd : c≤d) :
    findPrimeFactor15 p a c≤findPrimeFactor15 p b d := by
  unfold findPrimeFactor15
  gcongr
  · exact trialPrimeBudget_mono p c d hcd
  · exact scalarCeiling_mono _ _ (by omega)

theorem strict_prime_polynomial19 (p : Program) (m : Nat) :
    strictPrimeBudget19 p m≤1000000*(p.length+1)*(m+11)^12 := by
  have bound : strictPrimeBudget19 p m≤certifiedBudget15 p (m+1) := by
    unfold strictPrimeBudget19 certifiedBudget15
    rw [max_eq_left (by omega : 1≤m+1)]
    dsimp only
    gcongr <;> first
      | (apply scalarCeiling_mono; omega)
      | (apply find_factor_mono19 <;> omega)
      | omega
  exact bound.trans (by simpa only [show m+1+10=m+11 by omega] using certifiedBudget_polynomial p (m+1))

theorem strict_prime_closed19 (m : Nat) :
    ∃t,Eval SIM14.D2Program15.d2Program15 [.nat m] strictPrimeBody19
      (optionNatVal (strictPrimeC17 m).1) t ∧ t≤1000000*168*(m+11)^12 := by
  obtain ⟨t,run,bound⟩ := strict_prime_execution19 SIM14.D2Program15.d2Program15 rfl rfl rfl rfl rfl m
  exact ⟨t,run,(bound.trans (strict_prime_polynomial19 _ m))⟩

def optionZero19 : Expr := .ite (.isnil (.var 0)) (.lit 0) (.fst (.var 0))

theorem option_zero_execution19 (p : Program) (answer : Option Nat) (rest : List Value) :
    Eval p (optionNatVal answer::rest) optionZero19 (.nat (answer.getD 0)) 5 := by
  cases answer with
  | none =>
    have h := Eval.ite_pos (no:=Expr.fst (.var 0)) (by decide : (1:Nat)≠0)
      (Eval.isnil_nil (Eval.var (p:=p) (rfl : (optionNatVal none::rest)[0]?=some .nil)))
      (Eval.lit (p:=p) (optionNatVal none::rest) 0)
    simpa only [optionZero19,Nat.size_zero,Nat.size_one] using h
  | some q =>
    have h := Eval.ite_zero (yes:=Expr.lit 0)
      (Eval.isnil_pair (Eval.var (p:=p) (rfl : (optionNatVal (some q)::rest)[0]?=some (.pair (.nat q) .nil))))
      (Eval.fst (Eval.var (p:=p) (rfl : (optionNatVal (some q)::rest)[0]?=some (.pair (.nat q) .nil))))
    simpa only [optionZero19] using h

def primeValueBody19 : Expr := .letE strictPrimeBody19 optionZero19

theorem prime_value_execution19 (m : Nat) :
    ∃t,Eval SIM14.D2Program15.d2Program15 [.nat m] primeValueBody19 (.nat (Parameters18.primeValue18 m)) t ∧
      t≤168000006*(m+11)^12 := by
  obtain ⟨t,run,bound⟩ := strict_prime_closed19 m
  have result := Eval.letE run (option_zero_execution19 SIM14.D2Program15.d2Program15 (strictPrimeC17 m).1 [.nat m])
  refine ⟨t+6,result,?_⟩
  have power : 1≤(m+11)^12 := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem prime_value_certified_execution19 (m : Nat) (hm : 0<m) :
    (∃t,Eval SIM14.D2Program15.d2Program15 [.nat m] primeValueBody19 (.nat (Parameters18.primeValue18 m)) t ∧
      t≤168000006*(m+11)^12) ∧ Sampling.PrimeModulus (Parameters18.primeValue18 m) ∧
      m<Parameters18.primeValue18 m ∧ Parameters18.primeValue18 m≤2*m := by
  have spec := Parameters18.primeValue18_spec m hm
  exact ⟨prime_value_execution19 m,spec.2⟩

end SmallDiameterColoring.D3C65.SamplingCost19
