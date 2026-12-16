import SmallDiameterColoring.ArithmeticPrograms14

namespace SmallDiameterColoring.SIM14.Parameters

open Arithmetic

def logLabel : Nat := 104
def ellLabel : Nat := 105

def logBody : Expr :=
  .ite (.bin .le (.lit 2) (.var 0))
    (.letE (.call logLabel [.bin .div (.var 0) (.lit 2)])
      (.bin .add (.var 0) (.lit 1))) (.lit 0)

def ellBody : Expr :=
  .letE (.call logLabel [.bin .add (.var 0) (.lit 1)])
    (.bin .add (.var 0) (.lit 1))

def logTime (p : Program) (n : Nat) : Nat :=
  if h : n≥2 then logTime p (n/2)+p.length+17+scalarCost .le 2 n+
    scalarCost .div n 2+scalarCost .add (Nat.log2 (n/2)) 1
  else 6+scalarCost .le 2 n
termination_by n
decreasing_by exact Nat.log2_terminates n h

theorem log_body_execution (p : Program) (hp : lookup p logLabel=some logBody) (n : Nat) :
    Eval p [.nat n] logBody (.nat (Nat.log2 n)) (logTime p n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h2size : (2 : Nat).size=2 := by simpa using (Nat.size_pow (n := 1))
    by_cases hn : n≥2
    · have hc : Eval p [.nat n] (.bin .le (.lit 2) (.var 0)) (.nat 1)
          (4+scalarCost .le 2 n) := by
        convert Eval.bin BinOp.le (Eval.lit (p := p) [.nat n] 2) (Eval.var (rfl : ([Value.nat n] : List Value)[0]?=some (.nat n))) using 1 <;>
          simp [evalOp,hn,h2size]
      have hd : Eval p [.nat n] (.bin .div (.var 0) (.lit 2)) (.nat (n/2))
          (4+scalarCost .div n 2) := by
        convert Eval.bin BinOp.div (Eval.var (p := p) (rfl : ([Value.nat n] : List Value)[0]?=some (.nat n))) (Eval.lit [.nat n] 2) using 1 <;> simp [evalOp,h2size]
      have ha : Evals p [.nat n] [.bin .div (.var 0) (.lit 2)] [.nat (n/2)]
          (6+scalarCost .div n 2) := by
        convert Evals.cons hd (Evals.nil [.nat n]) using 1 <;> omega
      have hr := Eval.call ha hp (ih (n/2) (Nat.log2_terminates n hn))
      have hb : Eval p [.nat (Nat.log2 (n/2)),.nat n] (.bin .add (.var 0) (.lit 1))
          (.nat (Nat.log2 (n/2)+1)) (3+scalarCost .add (Nat.log2 (n/2)) 1) := by
        convert Eval.bin BinOp.add (Eval.var (p := p)
          (rfl : ([Value.nat (Nat.log2 (n/2)),.nat n] : List Value)[0]?=some (.nat (Nat.log2 (n/2)))))
          (Eval.lit [.nat (Nat.log2 (n/2)),.nat n] 1) using 1 <;> simp [evalOp]
      have h := Eval.ite_pos (no := Expr.lit 0) (by decide : (1 : Nat)≠0) hc (Eval.letE hr hb)
      have he : Nat.log2 n=Nat.log2 (n/2)+1 := by rw [Nat.log2]; simp [hn]
      have ht : logTime p n=logTime p (n/2)+p.length+17+scalarCost .le 2 n+
          scalarCost .div n 2+scalarCost .add (Nat.log2 (n/2)) 1 := by rw [logTime,dif_pos hn]
      convert h using 1 <;> simp only [logBody,ht,he,Nat.size_one] <;> ring
    · have hc : Eval p [.nat n] (.bin .le (.lit 2) (.var 0)) (.nat 0)
          (4+scalarCost .le 2 n) := by
        convert Eval.bin BinOp.le (Eval.lit (p := p) [.nat n] 2) (Eval.var (rfl : ([Value.nat n] : List Value)[0]?=some (.nat n))) using 1 <;>
          simp [evalOp,hn,h2size]
      have h := Eval.ite_zero (yes := Expr.letE (.call logLabel [.bin .div (.var 0) (.lit 2)])
          (.bin .add (.var 0) (.lit 1))) hc (Eval.lit (p := p) [.nat n] 0)
      have he : Nat.log2 n=0 := by rw [Nat.log2]; simp [hn]
      have ht : logTime p n=6+scalarCost .le 2 n := by rw [logTime,dif_neg hn]
      convert h using 1 <;> simp only [logBody,ht,he,Nat.size_zero] <;> omega

theorem logTime_bound (p : Program) (n : Nat) :
    logTime p n≤(n+1)*(p.length+30+3*scalarCeiling (n+3)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc : scalarCost .le 2 n≤scalarCeiling (n+3) := by
      apply (scalarCost_bound .le 2 n (n+5) (by omega) (by omega) ?_).trans
        (show 1+(3*(n+5)+1)^3≤scalarCeiling (n+3) from Nat.le_refl _)
      simp [evalOp]; split <;> omega
    by_cases hn : n≥2
    · have hdiv : scalarCost .div n 2≤scalarCeiling (n+3) := by
        apply scalarCost_bound .div n 2 (n+5) (by omega) (by omega)
        simp [evalOp]
        exact (Nat.div_le_self _ _).trans (by omega)
      have hadd : scalarCost .add (Nat.log2 (n/2)) 1≤scalarCeiling (n+3) := by
        have hl := (Nat.log2_le_self (n/2)).trans (Nat.div_le_self n 2)
        apply scalarCost_bound .add _ _ (n+5) (by omega) (by omega)
        simp only [evalOp]; omega
      have hd := Nat.log2_terminates n hn
      have hi := ih (n/2) hd
      have hm := scalarCeiling_mono (n/2+3) (n+3) (by have hh := Nat.div_le_self n 2; omega)
      have hi' : logTime p (n/2)≤(n/2+1)*(p.length+30+3*scalarCeiling (n+3)) :=
        hi.trans (Nat.mul_le_mul_left _ (by omega))
      rw [logTime,dif_pos hn]
      nlinarith
    · rw [logTime,dif_neg hn]
      nlinarith

theorem log_source_execution (p : Program) (hp : lookup p logLabel=some logBody) (n : Nat) :
    ∃ ticks, Eval p [.nat n] (.call logLabel [.var 0]) (.nat (D2.log2C n).1) ticks ∧
      ticks≤(n+1)*(p.length+30+3*scalarCeiling (n+3))+p.length+4 := by
  have ha : Evals p [.nat n] [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have h := Eval.call ha hp (log_body_execution p hp n)
  rw [D2.log2C_value]
  exact ⟨_,h,by have hb := logTime_bound p n; omega⟩

theorem ell_body_execution (p : Program) (hp : lookup p logLabel=some logBody) (initial : Nat) :
    ∃ ticks, Eval p [.nat initial] ellBody (.nat (D2.ellC initial).1) ticks ∧
      ticks≤logTime p (initial+1)+p.length+scalarCost .add initial 1+
        scalarCost .add (Nat.log2 (initial+1)) 1+20 := by
  have ha : Eval p [.nat initial] (.bin .add (.var 0) (.lit 1)) (.nat (initial+1))
      (3+scalarCost .add initial 1) := by
    convert Eval.bin BinOp.add (Eval.var (p := p) (rfl : ([Value.nat initial] : List Value)[0]?=some (.nat initial)))
      (Eval.lit [.nat initial] 1) using 1 <;> simp [evalOp]
  have hargs := Evals.cons ha (Evals.nil [.nat initial])
  have hr := Eval.call hargs hp (log_body_execution p hp (initial+1))
  have hb : Eval p [.nat (Nat.log2 (initial+1)),.nat initial] (.bin .add (.var 0) (.lit 1))
      (.nat (Nat.log2 (initial+1)+1)) (3+scalarCost .add (Nat.log2 (initial+1)) 1) := by
    convert Eval.bin BinOp.add (Eval.var (p := p)
      (rfl : ([Value.nat (Nat.log2 (initial+1)),.nat initial] : List Value)[0]?=some (.nat (Nat.log2 (initial+1)))))
      (Eval.lit [.nat (Nat.log2 (initial+1)),.nat initial] 1) using 1 <;> simp [evalOp]
  have h := Eval.letE hr hb
  refine ⟨logTime p (initial+1)+p.length+scalarCost .add initial 1+
    scalarCost .add (Nat.log2 (initial+1)) 1+10,?_,?_⟩
  · convert h using 1 <;> (try simp only [ellBody,D2.ellC,D2.log2C_value]) <;> ring
  · omega

end SmallDiameterColoring.SIM14.Parameters
