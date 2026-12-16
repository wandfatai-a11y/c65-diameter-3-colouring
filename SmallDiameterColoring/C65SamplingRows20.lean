import SmallDiameterColoring.C65SamplingSample20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def routeVal20 {n : Nat} (r : Route n) : Value := listVal [.nat r.v.val,.nat r.a.val,.nat r.b.val,.nat r.w.val]
def rowVal20 {n : Nat} (row : Route n × Nat) : Value := .pair (routeVal20 row.1) (.nat row.2)
def rowsVal20 {n : Nat} (rows : List (Route n × Nat)) : Value := listVal (rows.map rowVal20)

def sumRowsBody20 : Expr := .ite (.isnil (.var 0)) (.lit 0)
  (.letE (.call 9410 [.snd (.var 0)]) (.bin .add (.snd (.fst (.var 1))) (.var 0)))
def sumFactor20 (P : Program) : Nat := P.length+50

theorem sum_rows_eval20 {n : Nat} (P : Program) (code:lookup P 9410=some sumRowsBody20)
    (rows : List (Route n × Nat)) :
    BoundedRun P [rowsVal20 rows] sumRowsBody20 (.nat (sumRows19 rows).1)
      (sumFactor20 P*(sumRows19 rows).2) := by
  induction rows with
  | nil =>
    have test:Eval P [rowsVal20 ([]:List (Route n×Nat))] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨5,?_,by simp [sumRows19,sumFactor20]⟩
    simpa only [sumRowsBody20,sumRows19,Nat.size_one,Nat.size_zero] using
      Eval.ite_pos (no:=.letE (.call 9410 [.snd (.var 0)]) (.bin .add (.snd (.fst (.var 1))) (.var 0)))
        (by decide: (1:Nat)≠0) test (Eval.lit _ 0)
  | cons row rows ih =>
    obtain ⟨tr,hr,hR⟩:=ih
    let env0:=[rowsVal20 (row::rows)]
    let env1:=Value.nat (sumRows19 rows).1::env0
    have args:Evals P env0 [.snd (.var 0)] [rowsVal20 rows] 4 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)
    have recurse:=Eval.call args code hr
    have weight:Eval P env1 (.snd (.fst (.var 1))) (.nat row.2) 4 :=
      Eval.snd (Eval.fst (Eval.var rfl))
    have added:=Eval.bin BinOp.add weight (Eval.var (p:=P) (env:=env1) (i:=0) rfl)
    have tested:Eval P env0 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    refine ⟨2+((4+tr+P.length+1)+(4+1+scalarCost .add row.2 (sumRows19 rows).1)+1)+1,?_,?_⟩
    · simpa only [sumRowsBody20,sumRows19,add19,natOp19,evalOp,env0,env1] using
        Eval.ite_zero (yes:=.lit 0) tested (Eval.letE recurse added)
    · simp only [sumRows19,add19,natOp19]
      unfold sumFactor20 at *
      nlinarith

def endpointTestBody20 : Expr :=
  .letE (.bin .eq (.fst (.fst (.var 0))) (.var 1))
    (.letE (.bin .eq (.fst (.snd (.snd (.snd (.fst (.var 1)))))) (.var 2))
      (.ite (.var 1) (.lit 1) (.var 0)))

theorem endpoint_test_eval20 {n : Nat} (P : Program) (u : Fin n) (row : Route n × Nat) :
    BoundedRun P [rowVal20 row,.nat u.val] endpointTestBody20 (boolVal (endpointTest19 u row).1)
      (100*(endpointTest19 u row).2) := by
  let a:=decide (row.1.v.val=u.val)
  let b:=decide (row.1.w.val=u.val)
  let env0:=[rowVal20 row,Value.nat u.val]
  let env1:=boolVal a::env0
  let env2:=boolVal b::env1
  have left:Eval P env0 (.bin .eq (.fst (.fst (.var 0))) (.var 1)) (boolVal a)
      (5+scalarCost .eq row.1.v.val u.val) := by
    simpa [a,evalOp,boolVal] using Eval.bin BinOp.eq
      (Eval.fst (Eval.fst (Eval.var (p:=P) (env:=env0) (i:=0) rfl))) (Eval.var (p:=P) (env:=env0) (i:=1) rfl)
  have right:Eval P env1 (.bin .eq (.fst (.snd (.snd (.snd (.fst (.var 1)))))) (.var 2)) (boolVal b)
      (10+scalarCost .eq row.1.w.val u.val) := by
    simpa [b,evalOp,boolVal] using Eval.bin BinOp.eq
      (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.fst (Eval.var (p:=P) (env:=env1) (i:=1) rfl))))))
      (Eval.var (p:=P) (env:=env1) (i:=2) rfl)
  have choice:BoundedRun P env2 (.ite (.var 1) (.lit 1) (.var 0)) (boolVal (a||b)) 6 := by
    have cond:Eval P env2 (.var 1) (boolVal a) 2 := Eval.var rfl
    have other:Eval P env2 (.var 0) (boolVal b) 1 := Eval.var rfl
    cases h:a with
    | false =>
      simp only [h,boolVal,Bool.false_or,ite_false,Bool.false_eq_true] at cond ⊢
      exact ⟨4,Eval.ite_zero (yes:=.lit 1) cond other,by decide⟩
    | true =>
      simp only [h,boolVal,Bool.true_or,ite_true] at cond ⊢
      refine ⟨6,?_,by decide⟩
      simpa only [Nat.size_one,Nat.reduceAdd] using Eval.ite_pos (no:=.var 0) (by decide:(1:Nat)≠0) cond (Eval.lit _ 1)
  obtain ⟨tc,hc,hC⟩:=choice
  refine ⟨(5+scalarCost .eq row.1.v.val u.val)+((10+scalarCost .eq row.1.w.val u.val)+tc+1)+1,?_,?_⟩
  · simpa only [endpointTestBody20,endpointTest19,eq19,a,b,env0,env1,env2] using Eval.letE left (Eval.letE right hc)
  · simp only [endpointTest19,eq19]
    omega

def endpointScan20 : Expr := filterLoopBody 9412 9411
def endpointRowsBody20 : Expr := .letE (.call 9412 [.var 1,.var 0]) (.call 9410 [.var 0])
def endpointFactor20 (P : Program) : Nat := loopFactor P 100+sumFactor20 P+2*P.length+20

theorem endpoint_rows_eval20 {n : Nat} (P : Program)
    (h9410:lookup P 9410=some sumRowsBody20) (h9411:lookup P 9411=some endpointTestBody20)
    (h9412:lookup P 9412=some endpointScan20) (u : Fin n) (rows : List (Route n×Nat)) :
    BoundedRun P [.nat u.val,rowsVal20 rows] endpointRowsBody20 (.nat (endpointRows19 u rows).1)
      (endpointFactor20 P*(endpointRows19 u rows).2) := by
  let kept:=Costed.filterM (endpointTest19 u) rows
  obtain ⟨tf,hf,hF⟩:=filter_loop_execution P 9412 9411 endpointTestBody20 h9412 h9411
    rowVal20 (endpointTest19 u) rows (.nat u.val) 100 (by intro row hr;exact endpoint_test_eval20 P u row)
  obtain ⟨ts,hs,hS⟩:=sum_rows_eval20 P h9410 kept.1
  let env0:=[Value.nat u.val,rowsVal20 rows]
  let env1:=rowsVal20 kept.1::env0
  have af:Evals P env0 [.var 1,.var 0] [rowsVal20 rows,.nat u.val] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have filter:=Eval.call af h9412 hf
  have aS:Evals P env1 [.var 0] [rowsVal20 kept.1] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have summed:=Eval.call aS h9410 hs
  refine ⟨6+tf+P.length+1+(3+ts+P.length+1)+1,?_,?_⟩
  · simpa only [endpointRowsBody20,endpointRows19,kept,env0,env1,rowsVal20] using Eval.letE filter summed
  · unfold endpointRows19 endpointFactor20
    dsimp only [kept] at *
    nlinarith

def rowEntries20 : Program := [(9410,sumRowsBody20),(9411,endpointTestBody20),(9412,endpointScan20),(9413,endpointRowsBody20)]
def rowProgram20 : Program := samplingProgram20++rowEntries20

theorem endpoint_rows_closed_eval20 {n : Nat} (u : Fin n) (rows : List (Route n×Nat)) :
    BoundedRun rowProgram20 [.nat u.val,rowsVal20 rows] endpointRowsBody20
      (.nat (endpointRows19 u rows).1) (endpointFactor20 rowProgram20*(endpointRows19 u rows).2) :=
  endpoint_rows_eval20 rowProgram20 rfl rfl rfl u rows

end SmallDiameterColoring.D3C65.SamplingRAM20
