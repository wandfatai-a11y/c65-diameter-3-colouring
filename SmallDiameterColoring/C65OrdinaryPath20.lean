import SmallDiameterColoring.C65OrdinaryFavorable20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem and_run_path20 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha;obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=b) ha (Eval.lit env 0),by simp;omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=.lit 0) (by decide) ha hb,by simp;omega⟩

-- Environment: edges, domains, v, u, x, y, vertex order.
def binary3Body20 : Expr :=
  andExpr (andExpr (andExpr (andExpr (andExpr (andExpr (andExpr
    (notExpr20 (.bin .eq (.var 2) (.var 3)))
    (.call 20 [.var 1,.var 2])) (.call 20 [.var 1,.var 3]))
    (.call 25 [.var 1,.var 4])) (.call 25 [.var 1,.var 5]))
    (.call 0 [.pair (.var 2) (.var 4),.var 0]))
    (.call 0 [.pair (.var 4) (.var 5),.var 0]))
    (.call 0 [.pair (.var 5) (.var 3),.var 0])

def binary3Time20 (p : Program) (n : Nat) : Nat :=
  2*ternaryTime15 p n+2*binaryTime15 p n+3*memFactor p (n+3)*(n*n+1)+eqBudget (n+3)+10*p.length+1000

theorem binary3_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v u x y : Fin n) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat x.val,.nat y.val,.nat n]
      binary3Body20 (boolVal (decide (Binary3Path G s v u x y))) (binary3Time20 p n) := by
  let env := [edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat x.val,.nat y.val,.nat n]
  obtain ⟨tv,hv,hV⟩ := ternary_body_execution15 p h0 h14 s hs v
  obtain ⟨tu,hu,hU⟩ := ternary_body_execution15 p h0 h14 s hs u
  obtain ⟨bx,hx,hX⟩ := binary_source_execution15 p h0 s hs x
  obtain ⟨byy,hy,hY⟩ := binary_source_execution15 p h0 s hs y
  have callTv : BoundedRun p env (.call 20 [.var 1,.var 2]) (boolVal (Exec.ternaryC s v).1) (ternaryTime15 p n+p.length+20) :=
    ⟨8+tv+p.length+1,Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env))) h20 hv,by omega⟩
  have callTu : BoundedRun p env (.call 20 [.var 1,.var 3]) (boolVal (Exec.ternaryC s u).1) (ternaryTime15 p n+p.length+20) :=
    ⟨9+tu+p.length+1,Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env))) h20 hu,by omega⟩
  have callBx : BoundedRun p env (.call 25 [.var 1,.var 4]) (boolVal (Exec.binaryC s x).1) (binaryTime15 p n+p.length+20) :=
    ⟨10+bx+p.length+1,Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env))) h25 hx,by omega⟩
  have callBy : BoundedRun p env (.call 25 [.var 1,.var 5]) (boolVal (Exec.binaryC s y).1) (binaryTime15 p n+p.length+20) :=
    ⟨11+byy+p.length+1,Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env))) h25 hy,by omega⟩
  have edgeA := edge_query_execution15 p h0 G he v x env 2 4 0 rfl rfl rfl
  have edgeB := edge_query_execution15 p h0 G he x y env 4 5 0 rfl rfl rfl
  have edgeC := edge_query_execution15 p h0 G he y u env 5 3 0 rfl rfl rfl
  have comparison : BoundedRun p env (notExpr20 (.bin .eq (.var 2) (.var 3))) (boolVal (decide (u≠v))) (eqBudget (n+3)+100) := by
    have eq := Eval.bin .eq (Eval.var (p:=p) (show env[2]?=some (.nat v.val) from rfl)) (Eval.var (show env[3]?=some (.nat u.val) from rfl))
    have neg := Eval.bin .eq eq (Eval.lit env 0)
    refine ⟨(3+4+scalarCost .eq v.val u.val)+(Nat.size 0+1)+scalarCost .eq (evalOp .eq v.val u.val) 0,?_,?_⟩
    · by_cases h : v=u
      · subst u;simpa [notExpr20,evalOp,boolVal] using neg
      · have hn : v.val≠u.val := by intro hh;exact h (Fin.ext hh)
        simpa [notExpr20,evalOp,boolVal,h,Ne.symm h,hn] using neg
    · have fee := eq_scalar_bound v.val u.val (n+3) (by have := v.isLt;omega) (by have := u.isLt;omega)
      have little : scalarCost .eq (evalOp .eq v.val u.val) 0≤10 := by
        by_cases h : v.val=u.val <;> norm_num [scalarCost,evalOp,h]
      simp only [Nat.size_zero]
      omega
  obtain ⟨t,ht,hT⟩ := and_run_path20 (and_run_path20 (and_run_path20 (and_run_path20 (and_run_path20
    (and_run_path20 (and_run_path20 comparison callTv) callTu) callBx) callBy) edgeA) edgeB) edgeC
  have value : (Ordinary19.binary3PathC19 G s v u x y).1=decide (Binary3Path G s v u x y) := by
    apply Bool.eq_iff_iff.mpr
    rw [Ordinary19.binary3Path_value19,decide_eq_true_eq]
  refine ⟨t,?_,?_⟩
  · change Eval p env binary3Body20 (boolVal (Ordinary19.binary3PathC19 G s v u x y).1) t at ht
    rw [value] at ht
    exact ht
  · unfold binary3Time20
    nlinarith

def binary3Program20 : Program := favorableProgram20++[(9301,binary3Body20)]

theorem concrete_binary3_execution20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v u x y : Fin n) :
    BoundedRun binary3Program20 [edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat x.val,.nat y.val,.nat n]
      binary3Body20 (boolVal (decide (Binary3Path G s v u x y))) (binary3Time20 binary3Program20 n) :=
  binary3_execution20 binary3Program20 rfl rfl rfl rfl G s hs he v u x y

end SmallDiameterColoring.D3C65.Ordinary20
