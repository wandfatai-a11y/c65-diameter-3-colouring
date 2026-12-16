import SmallDiameterColoring.C65SamplingFamily20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def sourceTestBody20 : Expr := .bin .eq (.fst (.fst (.var 0))) (.var 1)
def sourceScan20 : Expr := filterLoopBody 9461 9460
def sourceRowsBody20 : Expr := .letE (.call 9461 [.var 1,.var 0]) (.call 9410 [.var 0])
def sourceFactor20 (P : Program) : Nat := loopFactor P 2+sumFactor20 P+2*P.length+20

theorem source_test_eval20 {n : Nat} (P : Program) (v : Fin n) (row : Route n×Nat) :
    BoundedRun P [rowVal20 row,.nat v.val] sourceTestBody20 (boolVal (eq19 row.1.v.val v.val).1)
      (2*(eq19 row.1.v.val v.val).2) := by
  refine ⟨5+scalarCost .eq row.1.v.val v.val,?_,?_⟩
  · simpa [sourceTestBody20,eq19,evalOp,boolVal] using Eval.bin .eq
      (Eval.fst (Eval.fst (Eval.var (p:=P) (env:=[rowVal20 row,.nat v.val]) (i:=0) rfl)))
      (Eval.var (p:=P) (env:=[rowVal20 row,.nat v.val]) (i:=1) rfl)
  · dsimp [eq19];omega

theorem source_rows_eval20 {n : Nat} (P : Program)
    (h9410:lookup P 9410=some sumRowsBody20) (h9460:lookup P 9460=some sourceTestBody20)
    (h9461:lookup P 9461=some sourceScan20) (v : Fin n) (rows : List (Route n×Nat)) :
    BoundedRun P [.nat v.val,rowsVal20 rows] sourceRowsBody20 (.nat (sourceRows19 v rows).1)
      (sourceFactor20 P*(sourceRows19 v rows).2) := by
  let kept:=Costed.filterM (fun row:Route n×Nat=>eq19 row.1.v.val v.val) rows
  obtain ⟨tf,hf,hF⟩:=filter_loop_execution P 9461 9460 sourceTestBody20 h9461 h9460 rowVal20
    (fun row:Route n×Nat=>eq19 row.1.v.val v.val) rows (.nat v.val) 2
    (by intro row hr;exact source_test_eval20 P v row)
  obtain ⟨ts,hs,hS⟩:=sum_rows_eval20 P h9410 kept.1
  let env0:=[Value.nat v.val,rowsVal20 rows]
  let env1:=rowsVal20 kept.1::env0
  have af:Evals P env0 [.var 1,.var 0] [rowsVal20 rows,.nat v.val] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have filtered:=Eval.call af h9461 hf
  have aS:Evals P env1 [.var 0] [rowsVal20 kept.1] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have summed:=Eval.call aS h9410 hs
  refine ⟨6+tf+P.length+1+(3+ts+P.length+1)+1,?_,?_⟩
  · simpa only [sourceRowsBody20,sourceRows19,kept,env0,env1,rowsVal20] using Eval.letE filtered summed
  · unfold sourceRows19 sourceFactor20
    dsimp only [kept] at *
    nlinarith

def livePoint20 {n : Nat} (s : State n) (row : Route n×Nat) : Costed.Run Bool :=
  let a:=ternary19 s row.1.v
  let b:=ternary19 s row.1.w
  (a.1 && b.1,a.2+b.2+1)

def livePointBody20 : Expr := .letE (.call 9400 [.var 1,.fst (.fst (.var 0))])
  (.letE (.call 9400 [.var 2,.fst (.snd (.snd (.snd (.fst (.var 1)))))] ) (andExpr (.var 1) (.var 0)))

def livePointFactor20 (P : Program) (n : Nat) : Nat := ternaryFactor20 P n+2*P.length+100

theorem live_point_eval20 {n : Nat} (P : Program) (h0:lookup P 0=some memPairBody)
    (h9400:lookup P 9400=some Ordinary19.ternaryBody19) (s : State n) (row : Route n×Nat) :
    BoundedRun P [rowVal20 row,stateVal s] livePointBody20 (boolVal (livePoint20 s row).1)
      (livePointFactor20 P n*(livePoint20 s row).2) := by
  let a:=(ternary19 s row.1.v).1
  let b:=(ternary19 s row.1.w).1
  let env0:=[rowVal20 row,stateVal s]
  let env1:=boolVal a::env0
  let env2:=boolVal b::env1
  obtain ⟨ta,ha,hA⟩:=ternary_eval20 P h0 s row.1.v
  have aa:Evals P env0 [.var 1,.fst (.fst (.var 0))] [stateVal s,.nat row.1.v.val] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.fst (Eval.var rfl))) (Evals.nil _))
  have left:=Eval.call aa h9400 ha
  obtain ⟨tb,hb,hB⟩:=ternary_eval20 P h0 s row.1.w
  have ab:Evals P env1 [.var 2,.fst (.snd (.snd (.snd (.fst (.var 1)))))] [stateVal s,.nat row.1.w.val] 13 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.fst (Eval.var rfl)))))) (Evals.nil _))
  have right:=Eval.call ab h9400 hb
  have va:BoundedRun P env2 (.var 1) (boolVal a) 2 := ⟨_,Eval.var rfl,le_rfl⟩
  have vb:BoundedRun P env2 (.var 0) (boolVal b) 1 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨tc,hc,hC⟩:=and_eval20 va vb
  refine ⟨(8+ta+P.length+1)+((13+tb+P.length+1)+tc+1)+1,?_,?_⟩
  · simpa only [livePointBody20,livePoint20,a,b,env0,env1,env2] using Eval.letE left (Eval.letE right hc)
  · unfold livePointFactor20 livePoint20
    dsimp only
    nlinarith

def liveScan20 : Expr := filterLoopBody 9464 9463
def liveRowsBody20 : Expr := .call 9464 [.var 1,.var 0]
def liveFactor20 (P : Program) (n : Nat) : Nat := loopFactor P (livePointFactor20 P n)+P.length+20

theorem live_rows_eval20 {n : Nat} (P : Program) (h0:lookup P 0=some memPairBody)
    (h9400:lookup P 9400=some Ordinary19.ternaryBody19) (h9463:lookup P 9463=some livePointBody20)
    (h9464:lookup P 9464=some liveScan20) (s : State n) (rows : List (Route n×Nat)) :
    BoundedRun P [stateVal s,rowsVal20 rows] liveRowsBody20 (rowsVal20 (liveRows19 s rows).1)
      (liveFactor20 P n*(liveRows19 s rows).2) := by
  obtain ⟨tf,hf,hF⟩:=filter_loop_execution P 9464 9463 livePointBody20 h9464 h9463 rowVal20
    (livePoint20 s) rows (stateVal s) (livePointFactor20 P n)
    (by intro row hr;exact live_point_eval20 P h0 h9400 s row)
  have args:Evals P [stateVal s,rowsVal20 rows] [.var 1,.var 0] [rowsVal20 rows,stateVal s] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have positive:1≤(liveRows19 s rows).2 := by cases rows <;> simp only [liveRows19,Costed.filterM,Costed.filterMapM] <;> omega
  refine ⟨6+tf+P.length+1,Eval.call args h9464 hf,?_⟩
  unfold liveFactor20 liveRows19 at *
  change tf≤loopFactor P (livePointFactor20 P n)*(Costed.filterM (livePoint20 s) rows).2 at hF
  unfold livePoint20 at hF
  nlinarith

def liveEntries20 : Program := [(9460,sourceTestBody20),(9461,sourceScan20),(9462,sourceRowsBody20),
  (9463,livePointBody20),(9464,liveScan20),(9465,liveRowsBody20)]
def liveProgram20 : Program := familyProgram20++liveEntries20

theorem source_rows_closed_eval20 {n : Nat} (v : Fin n) (rows : List (Route n×Nat)) :
    BoundedRun liveProgram20 [.nat v.val,rowsVal20 rows] sourceRowsBody20 (.nat (sourceRows19 v rows).1)
      (sourceFactor20 liveProgram20*(sourceRows19 v rows).2) := source_rows_eval20 liveProgram20 rfl rfl rfl v rows

theorem live_rows_closed_eval20 {n : Nat} (s : State n) (rows : List (Route n×Nat)) :
    BoundedRun liveProgram20 [stateVal s,rowsVal20 rows] liveRowsBody20 (rowsVal20 (liveRows19 s rows).1)
      (liveFactor20 liveProgram20 n*(liveRows19 s rows).2) := live_rows_eval20 liveProgram20 rfl rfl rfl rfl s rows

end SmallDiameterColoring.D3C65.SamplingRAM20
