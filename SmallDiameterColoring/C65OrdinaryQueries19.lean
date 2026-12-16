import SmallDiameterColoring.C65OrdinaryBranches19

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec SIM14 SIM14.Propagation
set_option maxRecDepth 10000

-- The charged primitive is certified by an actual finite CommonMachine routine.
-- Its cost is an upper budget for that routine, not a unit price for membership.
def membershipC19 {n m : Nat} (query : Fin n×Fin m) (xs : List (Fin n×Fin m)) : Costed.Run Bool :=
  let r := memC query xs
  (r.1,memFactor rulesProgram15 (n+m+3)*r.2)

theorem membership_value19 {n m : Nat} (query : Fin n×Fin m) (xs : List (Fin n×Fin m)) :
    (membershipC19 query xs).1=decide (query∈xs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [membershipC19,memC_result,decide_eq_true_eq]

theorem membership_eval19 {n m : Nat} (query : Fin n×Fin m) (xs : List (Fin n×Fin m)) :
    ∃ticks, Eval rulesProgram15 [pairVal (indexPair query),pairsVal (xs.map indexPair)] memPairBody
      (boolVal (membershipC19 query xs).1) ticks ∧ ticks≤(membershipC19 query xs).2 := by
  obtain ⟨t,ht,hT⟩ := memPair_body_execution rulesProgram15 rfl (indexPair query) (xs.map indexPair) (n+m+3)
    (by have ha:=query.1.isLt; have hb:=query.2.isLt; dsimp [indexPair]; omega)
    (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have ha:=y.1.isLt
      have hb:=y.2.isLt
      dsimp [indexPair]
      omega)
  rw [memC_indexPair] at ht hT
  exact ⟨t,ht,hT⟩

def queryFee19 (N : Nat) : Nat := memFactor rulesProgram15 (2*N+6)

theorem membership_count19 {n m N : Nat} (query : Fin n×Fin m) (xs : List (Fin n×Fin m))
    (hn : n≤N) (hm : m≤N+3) : (membershipC19 query xs).2≤queryFee19 N*(xs.length+1) := by
  have factor : memFactor rulesProgram15 (n+m+3)≤queryFee19 N := by
    have power := Nat.pow_le_pow_left (by omega : 2*(n+m+3)+2≤2*(2*N+6)+2) 3
    unfold queryFee19 memFactor eqBudget
    omega
  exact Nat.mul_le_mul factor (memC_bound query xs)

theorem query_fee_polynomial19 (N : Nat) :
    queryFee19 N≤10000*(rulesProgram15.length+1)*(N+5)^3 := by
  unfold queryFee19 memFactor eqBudget
  generalize rulesProgram15.length=L
  ring_nf
  omega

def ternaryC19 {n : Nat} (s : State n) (v : Fin n) : Costed.Run Bool :=
  let a := membershipC19 (v,(0:Color)) s
  let b := membershipC19 (v,(1:Color)) s
  let c := membershipC19 (v,(2:Color)) s
  (a.1 && b.1 && c.1,a.2+b.2+c.2+3*rulesProgram15.length+2000)

theorem ternary_value19 {n : Nat} (s : State n) (v : Fin n) :
    (ternaryC19 s v).1=decide (Ternary s v) := by
  exact ternaryC_result s v

theorem ternary_count19 {n N : Nat} (s : State n) (v : Fin n) (hn : n≤N) :
    (ternaryC19 s v).2≤3*queryFee19 N*(s.length+1)+3*rulesProgram15.length+2000 := by
  have a := membership_count19 (v,(0:Color)) s hn (by omega : 3≤N+3)
  have b := membership_count19 (v,(1:Color)) s hn (by omega : 3≤N+3)
  have c := membership_count19 (v,(2:Color)) s hn (by omega : 3≤N+3)
  simp only [ternaryC19]
  nlinarith

def binaryC19 {n : Nat} (s : State n) (v : Fin n) : Costed.Run Bool :=
  let a := membershipC19 (v,(0:Color)) s
  let b := membershipC19 (v,(1:Color)) s
  let c := membershipC19 (v,(2:Color)) s
  ((a.1 && b.1 && !c.1) || (a.1 && !b.1 && c.1) || (!a.1 && b.1 && c.1),a.2+b.2+c.2+3*rulesProgram15.length+20000)

theorem binary_value19 {n : Nat} (s : State n) (v : Fin n) :
    (binaryC19 s v).1=decide (Binary s v) := by exact binaryC_value s v

theorem binary_count19 {n N : Nat} (s : State n) (v : Fin n) (hn : n≤N) :
    (binaryC19 s v).2≤3*queryFee19 N*(s.length+1)+3*rulesProgram15.length+20000 := by
  have a := membership_count19 (v,(0:Color)) s hn (by omega : 3≤N+3)
  have b := membership_count19 (v,(1:Color)) s hn (by omega : 3≤N+3)
  have c := membership_count19 (v,(2:Color)) s hn (by omega : 3≤N+3)
  simp only [binaryC19]
  nlinarith


theorem color_query_eval19 {n : Nat} (s : State n) (u : Fin n) (c : Color)
    (env : List Value) (i j : Nat) (hu : env[i]?=some (.nat u.val)) (hs : env[j]?=some (stateVal s)) :
    BoundedRun rulesProgram15 env (.call 0 [.pair (.var i) (.lit c.val),.var j])
      (boolVal (membershipC19 (u,c) s).1)
      ((membershipC19 (u,c) s).2+rulesProgram15.length+i+j+20) := by
  obtain ⟨t,ht,hT⟩ := stateQuery_execution rulesProgram15 rfl (s.map indexPair) u.val c.val (n+6)
    (by have:=u.isLt; omega) (by have:=c.isLt; omega)
    (by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      have a:=v.1.isLt
      have b:=v.2.isLt
      dsimp [indexPair]
      omega) env i j hu hs
  change Eval rulesProgram15 env (.call 0 [.pair (.var i) (.lit c.val),.var j])
    (boolVal (memC (indexPair (u,c)) (s.map indexPair)).1) t at ht
  rw [memC_indexPair] at ht
  have eq : (u.val,c.val)=indexPair (u,c) := rfl
  rw [eq,memC_indexPair] at hT
  have size : c.val.size≤2 := by fin_cases c <;> norm_num
  refine ⟨t,ht,?_⟩
  change t≤memFactor rulesProgram15 (n+3+3)*(memC (u,c) s).2+rulesProgram15.length+i+j+20
  simp only [show n+3+3=n+6 by omega]
  omega

private theorem and_eval19 {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun rulesProgram15 env a (boolVal x) A)
    (hb : BoundedRun rulesProgram15 env b (boolVal y) B) :
    BoundedRun rulesProgram15 env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha
  obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=b) ha (Eval.lit env 0),by simp; omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=.lit 0) (by decide) ha hb,by simp; omega⟩

def ternaryBody19 : Expr :=
  .letE (.call 0 [.pair (.var 1) (.lit 0),.var 0])
    (.letE (.call 0 [.pair (.var 2) (.lit 1),.var 1])
      (.letE (.call 0 [.pair (.var 3) (.lit 2),.var 2])
        (andExpr (.var 2) (andExpr (.var 1) (.var 0)))))

theorem ternary_eval19 {n : Nat} (s : State n) (u : Fin n) :
    BoundedRun rulesProgram15 [stateVal s,.nat u.val] ternaryBody19
      (boolVal (ternaryC19 s u).1) (ternaryC19 s u).2 := by
  let a := (membershipC19 (u,(0:Color)) s).1
  let b := (membershipC19 (u,(1:Color)) s).1
  let c := (membershipC19 (u,(2:Color)) s).1
  let env0 := [stateVal s,.nat u.val]
  let envA := boolVal a::env0
  let envB := boolVal b::envA
  let envC := boolVal c::envB
  obtain ⟨ta,ha,hA⟩ := color_query_eval19 s u 0 env0 1 0 rfl rfl
  obtain ⟨tb,hb,hB⟩ := color_query_eval19 s u 1 envA 2 1 rfl rfl
  obtain ⟨tc,hc,hC⟩ := color_query_eval19 s u 2 envB 3 2 rfl rfl
  have hVA : BoundedRun rulesProgram15 envC (.var 2) (boolVal a) 3 := ⟨_,Eval.var rfl,le_rfl⟩
  have hVB : BoundedRun rulesProgram15 envC (.var 1) (boolVal b) 2 := ⟨_,Eval.var rfl,le_rfl⟩
  have hVC : BoundedRun rulesProgram15 envC (.var 0) (boolVal c) 1 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨td,hd,hD⟩ := and_eval19 hVA (and_eval19 hVB hVC)
  refine ⟨ta+(tb+(tc+td+1)+1)+1,?_,?_⟩
  · simpa only [ternaryBody19,ternaryC19,a,b,c,Bool.and_assoc] using Eval.letE ha (Eval.letE hb (Eval.letE hc hd))
  · dsimp only [ternaryC19]
    omega

theorem binary_eval19 {n : Nat} (s : State n) (u : Fin n) :
    BoundedRun rulesProgram15 [stateVal s,.nat u.val] binaryBody15
      (boolVal (binaryC19 s u).1) (binaryC19 s u).2 := by
  let a := (membershipC19 (u,(0:Color)) s).1
  let b := (membershipC19 (u,(1:Color)) s).1
  let c := (membershipC19 (u,(2:Color)) s).1
  let env0 := [stateVal s,.nat u.val]
  let envA := boolVal a::env0
  let envB := boolVal b::envA
  obtain ⟨ta,ha,hA⟩ := color_query_eval19 s u 0 env0 1 0 rfl rfl
  obtain ⟨tb,hb,hB⟩ := color_query_eval19 s u 1 envA 2 1 rfl rfl
  obtain ⟨tc,hc,hC⟩ := color_query_eval19 s u 2 envB 3 2 rfl rfl
  have check := binary_checks_execution15 rulesProgram15 a b c (stateVal s) u.val
  have paid := binary_ticks_bound15 a b c
  refine ⟨ta+(tb+(tc+binaryTicks15 a b c+1)+1)+1,?_,?_⟩
  · simpa only [binaryBody15,binaryC19,binaryFlags15,a,b,c,membershipC19] using Eval.letE ha (Eval.letE hb (Eval.letE hc check))
  · dsimp only [binaryC19]
    omega

end SmallDiameterColoring.D3C65.Ordinary19
