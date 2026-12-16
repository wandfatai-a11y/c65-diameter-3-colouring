import SmallDiameterColoring.C65IntegerWeights18
import SmallDiameterColoring.CompositionalCosts
import SmallDiameterColoring.CommonMachine14

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec SIM14 IntegerWeights18

/-- The existing bit-tariffed RAM primitive, including its two environment reads. -/
def natOp19 (op : BinOp) (a b : Nat) : Costed.Run Nat :=
  (evalOp op a b,3+scalarCost op a b)

theorem natOp_execution19 (p : Program) (op : BinOp) (a b : Nat) :
    Eval p [.nat a,.nat b] (.bin op (.var 0) (.var 1)) (.nat (natOp19 op a b).1) (natOp19 op a b).2 := by
  exact Eval.bin op (Eval.var rfl) (Eval.var rfl)

def bitTariff19 (B : Nat) : Nat := 1+(3*B+1)^3

theorem scalar_size_bound19 (op : BinOp) (a b B : Nat)
    (ha : a.size≤B) (hb : b.size≤B) (hc : (evalOp op a b).size≤B) :
    scalarCost op a b≤bitTariff19 B := by
  unfold scalarCost bitTariff19
  gcongr
  omega

theorem size_power_bound19 {a B : Nat} (h : a≤2^B) : a.size≤B+1 := by
  apply Nat.size_le.mpr
  have power : 0<2^B := by positivity
  rw [Nat.pow_succ]
  omega

/-- Factorial loop: multiplication, binary predecessor and zero-test are charged at every iteration. -/
def factorialC19 : Nat → Costed.Run Nat
  | 0 => (1,16)
  | k+1 =>
    let prev := factorialC19 k
    let product := natOp19 .mul (k+1) prev.1
    (product.1,prev.2+product.2+scalarCost .sub (k+1) 1+scalarCost .eq (k+1) 0+17)

theorem factorial_value19 (n : Nat) : (factorialC19 n).1=denominator18 n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [factorialC19,natOp19,evalOp,ih,denominator18,Nat.factorial_succ]

def arithmeticBits19 (n : Nat) : Nat := n*(n+1)+1
def factorialBudget19 (n : Nat) : Nat := n*(3*bitTariff19 (arithmeticBits19 n)+20)+16

theorem factorial_bound19 (n : Nat) : (factorialC19 n).2≤factorialBudget19 n := by
  have valueBound : ∀k≤n,k.factorial≤2^(n*(n+1)) := by
    intro k hk
    exact (Nat.factorial_le hk).trans (denominator_binary18 n)
  have atomBound : ∀k≤n,k≤2^(n*(n+1)) := by
    intro k hk
    exact (Nat.self_le_factorial k).trans (valueBound k hk)
  have zeroSize : (0:Nat).size≤arithmeticBits19 n := by simp
  have oneSize : (1:Nat).size≤arithmeticBits19 n := by simp [arithmeticBits19]
  have bound : ∀k≤n,(factorialC19 k).2≤k*(3*bitTariff19 (arithmeticBits19 n)+20)+16 := by
    intro k
    induction k with
    | zero => intro hk; simp [factorialC19]
    | succ k ih =>
      intro hk
      have rec := ih (by omega)
      have sk : (k+1).size≤arithmeticBits19 n := size_power_bound19 (atomBound _ hk)
      have sf : k.factorial.size≤arithmeticBits19 n := size_power_bound19 (valueBound k (by omega))
      have product : (evalOp .mul (k+1) k.factorial).size≤arithmeticBits19 n := by
        change ((k+1)*k.factorial).size≤_
        rw [←Nat.factorial_succ]
        exact size_power_bound19 (valueBound _ hk)
      have mulFee := scalar_size_bound19 .mul (k+1) k.factorial _ sk sf product
      have subFee := scalar_size_bound19 .sub (k+1) 1 _ sk oneSize
        (by simpa only [evalOp,Nat.add_sub_cancel] using size_power_bound19 (atomBound k (by omega)))
      have eqFee := scalar_size_bound19 .eq (k+1) 0 _ sk zeroSize
        (by simpa only [evalOp,show k+1≠0 by omega,ite_false] using zeroSize)
      simp only [factorialC19,natOp19,factorial_value19,denominator18,Nat.add_mul,Nat.one_mul]
      omega
  exact bound n (le_refl _)

def add19 (a b : Nat) : Costed.Run Nat := natOp19 .add a b
def mul19 (a b : Nat) : Costed.Run Nat := natOp19 .mul a b
def div19 (a b : Nat) : Costed.Run Nat := natOp19 .div a b
def lt19 (a b : Nat) : Costed.Run Bool :=
  let result := natOp19 .lt a b
  (result.1==1,result.2+1)

theorem add_value19 (a b : Nat) : (add19 a b).1=a+b := rfl
theorem mul_value19 (a b : Nat) : (mul19 a b).1=a*b := rfl
theorem div_value19 (a b : Nat) : (div19 a b).1=a/b := rfl
theorem lt_value19 (a b : Nat) : (lt19 a b).1=decide (a<b) := by
  by_cases h : a<b <;> simp [lt19,natOp19,evalOp,h]

end SmallDiameterColoring.D3C65.SamplingCost19
