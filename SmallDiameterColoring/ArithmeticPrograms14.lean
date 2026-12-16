import SmallDiameterColoring.CommonMachine14
import SmallDiameterColoring.ParameterCost09

namespace SmallDiameterColoring.SIM14.Arithmetic

def appendLabel : Nat := 100
def rangeLabel : Nat := 101

-- Two shared routines. Neither receives a callback or a host evaluator.
def appendBody : Expr :=
  .ite (.isnil (.var 0)) (.var 1)
    (.pair (.fst (.var 0)) (.call appendLabel [.snd (.var 0),.var 1]))

def rangeBody : Expr :=
  .ite (.bin .eq (.var 0) (.lit 0)) .nil
    (.letE (.bin .sub (.var 0) (.lit 1))
      (.letE (.call rangeLabel [.var 0])
        (.call appendLabel [.var 0,.pair (.var 1) .nil])))

def appendTime (p : Program) (length : Nat) : Nat := 6+length*(p.length+14)

theorem append_body_execution (p : Program) (hp : lookup p appendLabel=some appendBody)
    (xs ys : List Value) :
    Eval p [listVal xs,listVal ys] appendBody (listVal (xs++ys)) (appendTime p xs.length) := by
  induction xs with
  | nil =>
    have hc : Eval p [listVal [],listVal ys] (.isnil (.var 0)) (.nat 1) 2 :=
      Eval.isnil_nil (Eval.var rfl)
    have hy : Eval p [listVal [],listVal ys] (.var 1) (listVal ys) 2 := Eval.var rfl
    have h : Eval p [listVal [],listVal ys] appendBody (listVal ys) (2+2+(1 : Nat).size+1) :=
      Eval.ite_pos (by decide : (1 : Nat)≠0) hc hy
    simpa [appendBody,appendTime,listVal] using h
  | cons x xs ih =>
    have hc : Eval p [listVal (x::xs),listVal ys] (.isnil (.var 0)) (.nat 0) 2 :=
      Eval.isnil_pair (Eval.var rfl)
    have ha : Evals p [listVal (x::xs),listVal ys] [.snd (.var 0),.var 1]
        [listVal xs,listVal ys] 7 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hr := Eval.call ha hp ih
    have hh : Eval p [listVal (x::xs),listVal ys] (.fst (.var 0)) x 2 :=
      Eval.fst (Eval.var rfl)
    have h := Eval.ite_zero (yes := .var 1) hc (Eval.pair hh hr)
    convert h using 1 <;> simp [appendBody,appendTime,listVal,List.foldr_append] <;> ring

def scalarCeiling (n : Nat) : Nat := 1+(3*(n+2)+1)^3

private theorem size_le_self (n : Nat) : n.size≤n :=
  Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))

theorem scalarCost_bound (op : BinOp) (a b M : Nat) (ha : a≤M) (hb : b≤M)
    (hr : evalOp op a b≤M) : scalarCost op a b≤1+(3*M+1)^3 := by
  have ha' : a.size≤M := (size_le_self a).trans ha
  have hb' : b.size≤M := (size_le_self b).trans hb
  have hr' : (evalOp op a b).size≤M := (size_le_self _).trans hr
  unfold scalarCost
  gcongr
  omega

def rangeTime (p : Program) : Nat → Nat
  | 0 => 5+scalarCost .eq 0 0
  | n+1 => rangeTime p n+appendTime p n+2*p.length+21+
      scalarCost .sub (n+1) 1+scalarCost .eq (n+1) 0

theorem range_body_execution (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (n : Nat) : Eval p [.nat n] rangeBody
      (listVal ((List.range n).map Value.nat)) (rangeTime p n) := by
  induction n with
  | zero =>
    have hc : Eval p [.nat 0] (.bin .eq (.var 0) (.lit 0)) (.nat 1)
        (2+scalarCost .eq 0 0) := by
      simpa [evalOp] using Eval.bin BinOp.eq (Eval.var (p := p) (rfl : ([Value.nat 0] : List Value)[0]?=some (.nat 0))) (Eval.lit [.nat 0] 0)
    have h : Eval p [.nat 0] rangeBody .nil ((2+scalarCost .eq 0 0)+1+(1 : Nat).size+1) :=
      Eval.ite_pos (by decide : (1 : Nat)≠0) hc (Eval.nil [.nat 0])
    convert h using 1 <;> simp [rangeBody,rangeTime,listVal] <;> omega
  | succ n ih =>
    have hc : Eval p [.nat (n+1)] (.bin .eq (.var 0) (.lit 0)) (.nat 0)
        (2+scalarCost .eq (n+1) 0) := by
      simpa [evalOp] using Eval.bin BinOp.eq (Eval.var (p := p) (rfl : ([Value.nat (n+1)] : List Value)[0]?=some (.nat (n+1)))) (Eval.lit [.nat (n+1)] 0)
    have hs : Eval p [.nat (n+1)] (.bin .sub (.var 0) (.lit 1)) (.nat n)
        (3+scalarCost .sub (n+1) 1) := by
      simpa [evalOp] using Eval.bin BinOp.sub (Eval.var (p := p) (rfl : ([Value.nat (n+1)] : List Value)[0]?=some (.nat (n+1)))) (Eval.lit [.nat (n+1)] 1)
    have hrecargs : Evals p [.nat n,.nat (n+1)] [.var 0] [.nat n] 3 :=
      Evals.cons (Eval.var rfl) (Evals.nil _)
    have hrec := Eval.call hrecargs hr ih
    let vs := (List.range n).map Value.nat
    have happ := append_body_execution p ha vs [.nat n]
    have haargs : Evals p [listVal vs,.nat n,.nat (n+1)] [.var 0,.pair (.var 1) .nil]
        [listVal vs,listVal [.nat n]] 8 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.nil _)) (Evals.nil _))
    have hresult := Eval.call haargs ha happ
    have h := Eval.ite_zero (yes := .nil) hc (Eval.letE hs (Eval.letE hrec hresult))
    convert h using 1 <;> simp [rangeBody,rangeTime,vs,List.range_succ,List.map_append,appendTime] <;> ring

theorem scalarCeiling_mono (n m : Nat) (h : n≤m) : scalarCeiling n≤scalarCeiling m := by
  unfold scalarCeiling
  gcongr

private theorem sub_step_bound (n : Nat) : scalarCost .sub (n+1) 1≤scalarCeiling n := by
  apply scalarCost_bound .sub _ _ (n+2) <;> simp [evalOp]

private theorem eq_step_bound (n : Nat) : scalarCost .eq (n+1) 0≤scalarCeiling n := by
  apply scalarCost_bound .eq _ _ (n+2) <;> simp [evalOp]

theorem rangeTime_bound (p : Program) (n : Nat) :
    rangeTime p n≤(n+1)^2*(3*p.length+50+2*scalarCeiling n) := by
  induction n with
  | zero => norm_num [rangeTime,scalarCost,evalOp,scalarCeiling]
  | succ n ih =>
    let B := 3*p.length+50+2*scalarCeiling (n+1)
    have hm := scalarCeiling_mono n (n+1) (by omega)
    have hbase : rangeTime p n≤(n+1)^2*B := by
      apply ih.trans
      apply Nat.mul_le_mul_left
      dsimp [B]
      omega
    have hsub := sub_step_bound n
    have heq := eq_step_bound n
    have hstep : appendTime p n+2*p.length+21+
        scalarCost .sub (n+1) 1+scalarCost .eq (n+1) 0≤(n+1)*B := by
      unfold appendTime
      dsimp [B]
      nlinarith
    have htotal : rangeTime p (n+1)≤(n+1)^2*B+(n+1)*B := by
      rw [rangeTime]
      omega
    calc
      rangeTime p (n+1)≤(n+1)^2*B+(n+1)*B := htotal
      _ = ((n+1)^2+(n+1))*B := by ring
      _ ≤ (n+1+1)^2*B := Nat.mul_le_mul_right _ (by nlinarith)

theorem range_source_execution (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (n : Nat) : ∃ ticks, Eval p [.nat n] (.call rangeLabel [.var 0])
      (listVal ((D2.rangeC n).1.map Value.nat)) ticks ∧
      ticks≤(n+1)^2*(3*p.length+50+2*scalarCeiling n)+p.length+4 := by
  have hb := range_body_execution p ha hr n
  have hargs : Evals p [.nat n] [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have h := Eval.call hargs hr hb
  rw [D2.rangeC_value]
  refine ⟨_,h,?_⟩
  have ht := rangeTime_bound p n
  omega

end SmallDiameterColoring.SIM14.Arithmetic
