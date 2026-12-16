import SmallDiameterColoring.CubePrograms15

set_option maxHeartbeats 4000000

namespace SmallDiameterColoring.SIM14.Parameters
open Arithmetic

-- k is a compile-time syntax parameter. The concrete callers use only 2,3,20.
def powExpr (i : Nat) : Nat → Expr
  | 0 => .lit 1
  | k+1 => .bin .mul (powExpr i k) (.var i)

def powTime (i a : Nat) : Nat → Nat
  | 0 => 2
  | k+1 => powTime i a k+i+1+scalarCost .mul (a^k) a

theorem pow_execution (p : Program) (env : List Value) (i a : Nat)
    (hv : env[i]?=some (.nat a)) (k : Nat) :
    Eval p env (powExpr i k) (.nat (a^k)) (powTime i a k) := by
  induction k with
  | zero => simpa only [powExpr,powTime,Nat.pow_zero,Nat.size_one] using Eval.lit (p := p) env 1
  | succ k ih =>
    convert Eval.bin BinOp.mul ih (Eval.var hv) using 1 <;>
      simp only [powExpr,powTime,evalOp,Nat.pow_succ] <;> omega

theorem powTime_bound (i a M k : Nat) (ha : a≤M) (hm : 1≤M) :
    powTime i a k≤2+k*(i+1+scalarCeiling (M^k)) := by
  induction k with
  | zero => simp [powTime]
  | succ k ih =>
    have hpow : M^k≤M^(k+1) := Nat.pow_le_pow_right hm (by omega)
    have hM : M≤M^(k+1) := Nat.le_pow (by omega)
    have hsc := scalarCost_bound .mul (a^k) a (M^(k+1)+2)
      (by have hh := Nat.pow_le_pow_left ha k; omega) (by omega)
      (by rw [evalOp,←Nat.pow_succ]; exact (Nat.pow_le_pow_left ha (k+1)).trans (by omega))
    have hmono := scalarCeiling_mono (M^k) (M^(k+1)) hpow
    have hmul := Nat.mul_le_mul_left k (show i + 1 + scalarCeiling (M^k) ≤ i + 1 + scalarCeiling (M^(k+1)) from by omega)
    change powTime i a k+i+1+scalarCost .mul (a^k) a≤_
    change scalarCost .mul (a^k) a≤scalarCeiling (M^(k+1)) at hsc
    nlinarith

def rBody : Expr := .call cubeCeilLabel [.var 0]
def dBody : Expr := .call cubeCeilLabel [powExpr 0 2]
def eBody : Expr :=
  .letE (.call ellLabel [.var 0])
    (.call cubeCeilLabel [.bin .mul (powExpr 0 3) (powExpr 2 2)])
def cutoffBody : Expr :=
  .letE (.call ellLabel [.var 0])
    (.letE (powExpr 0 20)
      (.ite (.bin .le (.var 3) (.var 0)) (.var 0) (.var 3)))

theorem r_body_execution (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (hs : lookup p cubeScanLabel=some cubeScanBody) (hc : lookup p cubeCeilLabel=some cubeCeilBody)
    (measure : Nat) :
    ∃ t, Eval p [.nat measure] rBody (.nat (D2.RC measure).1) t ∧
      t≤cubeBudget p measure+p.length+4 := by
  obtain ⟨t,ht,hb⟩ := cubeCeil_body_execution p ha hr hs measure
  have args : Evals p [.nat measure] [.var 0] [.nat measure] 3 :=
    Evals.cons (Eval.var rfl) (Evals.nil _)
  exact ⟨_,Eval.call args hc ht,by omega⟩

theorem d_body_execution (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (hs : lookup p cubeScanLabel=some cubeScanBody) (hc : lookup p cubeCeilLabel=some cubeCeilBody)
    (measure : Nat) :
    ∃ t, Eval p [.nat measure] dBody (.nat (D2.DC measure).1) t ∧
      t≤cubeBudget p (measure^2)+powTime 0 measure 2+p.length+3 := by
  obtain ⟨t,ht,hb⟩ := cubeCeil_body_execution p ha hr hs (measure^2)
  have pow := pow_execution p [.nat measure] 0 measure rfl 2
  have args := Evals.cons pow (Evals.nil [.nat measure])
  exact ⟨_,Eval.call args hc ht,by omega⟩

def ellBudget15 (p : Program) (initial : Nat) : Nat :=
  logTime p (initial+1)+p.length+scalarCost .add initial 1+
    scalarCost .add (Nat.log2 (initial+1)) 1+20

theorem e_body_execution (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (hs : lookup p cubeScanLabel=some cubeScanBody) (hc : lookup p cubeCeilLabel=some cubeCeilBody)
    (hl : lookup p logLabel=some logBody) (he : lookup p ellLabel=some ellBody)
    (initial measure : Nat) :
    ∃ t, Eval p [.nat initial,.nat measure] eBody (.nat (D2.EC initial measure).1) t ∧
      t≤ellBudget15 p initial+cubeBudget p ((D2.ell initial)^3*measure^2)+
        powTime 0 (D2.ell initial) 3+powTime 2 measure 2+
        scalarCost .mul ((D2.ell initial)^3) (measure^2)+2*p.length+10 := by
  obtain ⟨tl,el,hbl⟩ := ell_body_execution p hl initial
  have al : Evals p [.nat initial,.nat measure] [.var 0] [.nat initial] 3 :=
    Evals.cons (Eval.var rfl) (Evals.nil _)
  have cl := Eval.call al he el
  rw [D2.ellC_value] at cl
  have ep := pow_execution p [.nat (D2.ell initial),.nat initial,.nat measure]
    0 (D2.ell initial) rfl 3
  have mp := pow_execution p [.nat (D2.ell initial),.nat initial,.nat measure] 2 measure rfl 2
  have product := Eval.bin BinOp.mul ep mp
  obtain ⟨tc,ec,hbc⟩ := cubeCeil_body_execution p ha hr hs ((D2.ell initial)^3*measure^2)
  have ac := Evals.cons product (Evals.nil [.nat (D2.ell initial),.nat initial,.nat measure])
  have cc := Eval.call ac hc ec
  have result := Eval.letE cl cc
  refine ⟨tl+tc+powTime 0 (D2.ell initial) 3+powTime 2 measure 2+
    scalarCost .mul ((D2.ell initial)^3) (measure^2)+2*p.length+8,?_,?_⟩
  · convert result using 1 <;> (try simp only [eBody,D2.EC,D2.ellC_value,evalOp]) <;> ring
  · unfold ellBudget15
    omega

theorem cutoff_finish_execution (p : Program) (a b : Nat) (tail : List Value) :
    ∃ t, Eval p (.nat a::tail++[.nat b])
      (.ite (.bin .le (.var (tail.length+1)) (.var 0)) (.var 0) (.var (tail.length+1)))
      (.nat (max b a)) t ∧ t≤2*tail.length+10+scalarCost .le b a := by
  have hb : (.nat a::tail++[.nat b])[tail.length+1]?=some (.nat b) := by simp
  have cond := Eval.bin BinOp.le (Eval.var (p := p) hb)
    (Eval.var (p := p) (rfl : (Value.nat a::tail++[.nat b])[0]?=some (.nat a)))
  by_cases h : b≤a
  · have r := Eval.ite_pos (no := Expr.var (tail.length+1)) (by decide : (1 : Nat)≠0)
      (by simpa only [evalOp,if_pos h] using cond) (Eval.var (p := p)
        (rfl : (Value.nat a::tail++[.nat b])[0]?=some (.nat a)))
    refine ⟨tail.length+6+scalarCost .le b a,?_,by omega⟩
    convert r using 1 <;> simp only [max_eq_right h,Nat.size_one] <;> omega
  · have r := Eval.ite_zero (yes := Expr.var 0)
      (by simpa only [evalOp,if_neg h] using cond) (Eval.var (p := p) hb)
    refine ⟨2*tail.length+6+scalarCost .le b a,?_,by omega⟩
    convert r using 1 <;> (try simp only [max_eq_left (by omega : a≤b)]) <;> omega

theorem cutoff_body_execution (p : Program)
    (hl : lookup p logLabel=some logBody) (he : lookup p ellLabel=some ellBody)
    (initial absolute : Nat) :
    ∃ t, Eval p [.nat initial,.nat absolute] cutoffBody (.nat (D2.smallCutoffC initial absolute).1) t ∧
      t≤ellBudget15 p initial+powTime 0 (D2.ell initial) 20+
        scalarCost .le absolute ((D2.ell initial)^20)+p.length+20 := by
  obtain ⟨tl,el,hbl⟩ := ell_body_execution p hl initial
  have args : Evals p [.nat initial,.nat absolute] [.var 0] [.nat initial] 3 :=
    Evals.cons (Eval.var rfl) (Evals.nil _)
  have cl := Eval.call args he el
  rw [D2.ellC_value] at cl
  have ep := pow_execution p [.nat (D2.ell initial),.nat initial,.nat absolute] 0 (D2.ell initial) rfl 20
  obtain ⟨tf,ef,hbf⟩ := cutoff_finish_execution p ((D2.ell initial)^20) absolute
    [.nat (D2.ell initial),.nat initial]
  have result := Eval.letE cl (Eval.letE ep ef)
  refine ⟨3+tl+p.length+1+(powTime 0 (D2.ell initial) 20+tf+1)+1,?_,?_⟩
  · simpa only [cutoffBody,D2.smallCutoffC,D2.ellC_value,List.length_cons,List.length_nil,
      Nat.reduceAdd,List.cons_append,List.nil_append] using result
  · unfold ellBudget15
    simp only [List.length_cons,List.length_nil] at hbf
    omega

end SmallDiameterColoring.SIM14.Parameters
