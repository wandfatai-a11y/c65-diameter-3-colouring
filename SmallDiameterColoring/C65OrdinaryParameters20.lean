import SmallDiameterColoring.C65OrdinarySelector20
import SmallDiameterColoring.ParameterPrograms14

namespace SmallDiameterColoring.D3C65.Ordinary20
open SIM14 SIM14.Arithmetic SIM14.Parameters
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Descending integer square-root search. Both loop variables are machine naturals. -/
def sqrtLoopBody20 : Expr :=
  .ite (.bin .le (.bin .mul (.var 0) (.var 0)) (.var 1)) (.var 0)
    (.call 9333 [.bin .sub (.var 0) (.lit 1),.var 1])

def sqrtLoopTime20 (P : Program) (t : Nat) : Nat → Nat
  | 0 => 7+scalarCost .mul 0 0+scalarCost .le 0 t
  | k+1 => if (k+1)*(k+1)≤t then
      7+scalarCost .mul (k+1) (k+1)+scalarCost .le ((k+1)*(k+1)) t
    else sqrtLoopTime20 P t k+P.length+14+scalarCost .mul (k+1) (k+1)+
      scalarCost .le ((k+1)*(k+1)) t+scalarCost .sub (k+1) 1

theorem sqrt_loop_execution20 (P : Program) (code : lookup P 9333=some sqrtLoopBody20)
    (t k : Nat) : Eval P [.nat k,.nat t] sqrtLoopBody20
      (.nat (min k (Nat.sqrt t))) (sqrtLoopTime20 P t k) := by
  induction k with
  | zero =>
    have mul : Eval P [.nat 0,.nat t] (.bin .mul (.var 0) (.var 0)) (.nat 0)
        (2+scalarCost .mul 0 0) := by
      convert Eval.bin .mul (Eval.var (p := P) (rfl : ([Value.nat 0,.nat t] : List Value)[0]?=some (.nat 0))) (Eval.var (p := P) (rfl : ([Value.nat 0,.nat t] : List Value)[0]?=some (.nat 0))) using 1 <;> simp [evalOp]
    have cmp := Eval.bin .le mul (Eval.var (p := P) (rfl : ([Value.nat 0,.nat t] : List Value)[1]?=some (.nat t)))
    have cmp' : Eval P [.nat 0,.nat t] (.bin .le (.bin .mul (.var 0) (.var 0)) (.var 1))
        (.nat 1) (4+scalarCost .mul 0 0+scalarCost .le 0 t) := by
      convert cmp using 1 <;> simp [evalOp] <;> omega
    convert Eval.ite_pos (no := Expr.call 9333 [.bin .sub (.var 0) (.lit 1),.var 1])
      (by decide : (1:Nat)≠0) cmp' (Eval.var (p := P) (rfl : ([Value.nat 0,.nat t] : List Value)[0]?=some (.nat 0))) using 1 <;>
      simp [sqrtLoopBody20,sqrtLoopTime20] <;> omega
  | succ k ih =>
    have mul : Eval P [.nat (k+1),.nat t] (.bin .mul (.var 0) (.var 0)) (.nat ((k+1)*(k+1)))
        (2+scalarCost .mul (k+1) (k+1)) := by
      convert Eval.bin .mul (Eval.var (p := P) (rfl : ([Value.nat (k+1),.nat t] : List Value)[0]?=some (.nat (k+1)))) (Eval.var (p := P) (rfl : ([Value.nat (k+1),.nat t] : List Value)[0]?=some (.nat (k+1)))) using 1 <;> simp [evalOp]
    have cmp := Eval.bin .le mul (Eval.var (p := P) (rfl : ([Value.nat (k+1),.nat t] : List Value)[1]?=some (.nat t)))
    by_cases h : (k+1)*(k+1)≤t
    · have cmp' : Eval P [.nat (k+1),.nat t] (.bin .le (.bin .mul (.var 0) (.var 0)) (.var 1))
          (.nat 1) (4+scalarCost .mul (k+1) (k+1)+scalarCost .le ((k+1)*(k+1)) t) := by
        convert cmp using 1 <;> simp [evalOp,h] <;> omega
      have leq := Nat.le_sqrt.mpr h
      convert Eval.ite_pos (no := Expr.call 9333 [.bin .sub (.var 0) (.lit 1),.var 1])
        (by decide : (1:Nat)≠0) cmp' (Eval.var (p := P) (rfl : ([Value.nat (k+1),.nat t] : List Value)[0]?=some (.nat (k+1)))) using 1 <;>
        simp [sqrtLoopBody20,sqrtLoopTime20,h,Nat.min_eq_left leq] <;> omega
    · have cmp' : Eval P [.nat (k+1),.nat t] (.bin .le (.bin .mul (.var 0) (.var 0)) (.var 1))
          (.nat 0) (4+scalarCost .mul (k+1) (k+1)+scalarCost .le ((k+1)*(k+1)) t) := by
        convert cmp using 1 <;> simp [evalOp,h] <;> omega
      have dec : Eval P [.nat (k+1),.nat t] (.bin .sub (.var 0) (.lit 1)) (.nat k)
          (3+scalarCost .sub (k+1) 1) := by
        convert Eval.bin .sub (Eval.var (p := P) (rfl : ([Value.nat (k+1),.nat t] : List Value)[0]?=some (.nat (k+1))))
          (Eval.lit [.nat (k+1),.nat t] 1) using 1 <;> simp [evalOp]
      have args : Evals P [.nat (k+1),.nat t] [.bin .sub (.var 0) (.lit 1),.var 1]
          [.nat k,.nat t] (8+scalarCost .sub (k+1) 1) := by
        convert Evals.cons dec (Evals.cons (Eval.var (p := P) (rfl : ([Value.nat (k+1),.nat t] : List Value)[1]?=some (.nat t))) (Evals.nil _)) using 1 <;> omega
      have lt : Nat.sqrt t<k+1 := Nat.sqrt_lt.mpr (by omega)
      have eqmin : min k (Nat.sqrt t)=min (k+1) (Nat.sqrt t) := by omega
      convert Eval.ite_zero (yes := Expr.var 0) cmp' (Eval.call args code ih) using 1 <;>
        simp only [sqrtLoopBody20,sqrtLoopTime20,if_neg h,eqmin] <;> ring

def sqrtBody20 : Expr := .call 9333 [.var 0,.var 0]
theorem sqrt_execution20 (P : Program) (code : lookup P 9333=some sqrtLoopBody20) (t : Nat) :
    Eval P [.nat t] sqrtBody20 (.nat (Nat.sqrt t)) (sqrtLoopTime20 P t t+P.length+6) := by
  have args : Evals P [.nat t] [.var 0,.var 0] [.nat t,.nat t] 5 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have run := Eval.call args code (sqrt_loop_execution20 P code t t)
  convert run using 1 <;> simp [sqrtBody20,Nat.min_eq_right (Nat.sqrt_le_self t)] <;> omega


def sqrtFee20 (t : Nat) : Nat := 1+(3*((t+2)^2)+1)^3

theorem sqrt_primitive_fee20 (t k : Nat) (hk : k≤t) :
    scalarCost .mul k k≤sqrtFee20 t ∧ scalarCost .le (k*k) t≤sqrtFee20 t ∧
      scalarCost .sub k 1≤sqrtFee20 t := by
  have ht : t≤(t+2)^2 := by nlinarith
  have hs : k*k≤(t+2)^2 := by nlinarith
  have one : 1≤(t+2)^2 := by nlinarith
  have mul := scalarCost_bound .mul k k ((t+2)^2) (hk.trans ht) (hk.trans ht) (by simpa [evalOp] using hs)
  have cmp := scalarCost_bound .le (k*k) t ((t+2)^2) hs ht (by simp only [evalOp]; split <;> omega)
  have sub := scalarCost_bound .sub k 1 ((t+2)^2) (hk.trans ht) one (by simp only [evalOp]; omega)
  exact ⟨mul,cmp,sub⟩

theorem sqrt_loop_time_bound20 (P : Program) (t k : Nat) (hk : k≤t) :
    sqrtLoopTime20 P t k≤(k+1)*(P.length+20+3*sqrtFee20 t) := by
  induction k with
  | zero =>
    have h := sqrt_primitive_fee20 t 0 (by omega)
    simp only [Nat.zero_mul] at h
    simp only [sqrtLoopTime20,zero_add,one_mul]
    omega
  | succ k ih =>
    have h := sqrt_primitive_fee20 t (k+1) hk
    have hi := ih (by omega)
    simp only [sqrtLoopTime20]
    split <;> nlinarith

/-- The search is deliberately coarse; a fixed polynomial bound suffices. -/
theorem sqrt_time_polynomial20 (P : Program) (t : Nat) :
    sqrtLoopTime20 P t t+P.length+6≤10000*(P.length+1)*(t+3)^7 := by
  have bound := sqrt_loop_time_bound20 P t t (by omega)
  apply (Nat.add_le_add_right (Nat.add_le_add_right bound P.length) 6).trans
  unfold sqrtFee20
  ring_nf
  omega

end SmallDiameterColoring.D3C65.Ordinary20
