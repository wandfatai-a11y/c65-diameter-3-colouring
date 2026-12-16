import SmallDiameterColoring.C65SamplingMark20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def markRows20 {n : Nat} (G : EGraph n) (seeds : List (Fin n)) (rows : List (Route n×Nat)) : Costed.Run (List (Route n×Nat)) :=
  Costed.filterM (fun row => markedSample20 G row.1 seeds) rows

def markRowBody20 : Expr := .call 9432 [.fst (.var 0),listField 1 0,listField 1 1]
def markRowFactor20 (P : Program) (n : Nat) : Nat := markedFactor20 P n+P.length+30

theorem mark_row_eval20 {n : Nat} (P : Program) (h0:lookup P 0=some memPairBody)
    (h9430:lookup P 9430=some markPointBody20) (h9431:lookup P 9431=some markScan20)
    (h9432:lookup P 9432=some markedSampleBody20) (G : EGraph n) (seeds : List (Fin n)) (row : Route n×Nat) :
    BoundedRun P [rowVal20 row,listVal [edgesVal G,vertexListVal seeds]] markRowBody20
      (boolVal (markedSample20 G row.1 seeds).1) (markRowFactor20 P n*(markedSample20 G row.1 seeds).2) := by
  obtain ⟨t,ht,hT⟩:=marked_sample_eval20 P h0 h9430 h9431 G row.1 seeds
  have args:Evals P [rowVal20 row,listVal [edgesVal G,vertexListVal seeds]]
      [.fst (.var 0),listField 1 0,listField 1 1] [routeVal20 row.1,edgesVal G,vertexListVal seeds] 13 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.var rfl))
      (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.nil _)))
  have positive:1≤(markedSample20 G row.1 seeds).2 := by unfold markedSample20;dsimp only;omega
  refine ⟨13+t+P.length+1,Eval.call args h9432 ht,?_⟩
  unfold markRowFactor20
  nlinarith

def markRowsScan20 : Expr := filterLoopBody 9434 9433
def markRowsBody20 : Expr := .call 9434 [.var 0,exprList [.var 1,.var 2]]
def markRowsFactor20 (P : Program) (n : Nat) : Nat := loopFactor P (markRowFactor20 P n)+P.length+30

theorem mark_rows_eval20 {n : Nat} (P : Program) (h0:lookup P 0=some memPairBody)
    (h9430:lookup P 9430=some markPointBody20) (h9431:lookup P 9431=some markScan20)
    (h9432:lookup P 9432=some markedSampleBody20) (h9433:lookup P 9433=some markRowBody20)
    (h9434:lookup P 9434=some markRowsScan20) (G : EGraph n) (seeds : List (Fin n)) (rows : List (Route n×Nat)) :
    BoundedRun P [rowsVal20 rows,edgesVal G,vertexListVal seeds] markRowsBody20
      (rowsVal20 (markRows20 G seeds rows).1) (markRowsFactor20 P n*(markRows20 G seeds rows).2) := by
  obtain ⟨tf,hf,hF⟩:=filter_loop_execution P 9434 9433 markRowBody20 h9434 h9433 rowVal20
    (fun row=>markedSample20 G row.1 seeds) rows (listVal [edgesVal G,vertexListVal seeds]) (markRowFactor20 P n)
    (by intro row hr;exact mark_row_eval20 P h0 h9430 h9431 h9432 G seeds row)
  have args:Evals P [rowsVal20 rows,edgesVal G,vertexListVal seeds] [.var 0,exprList [.var 1,.var 2]]
      [rowsVal20 rows,listVal [edgesVal G,vertexListVal seeds]] 12 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil _))) (Evals.nil _))
  have positive:1≤(markRows20 G seeds rows).2 := by cases rows <;> simp only [markRows20,Costed.filterM,Costed.filterMapM] <;> omega
  refine ⟨12+tf+P.length+1,Eval.call args h9434 hf,?_⟩
  unfold markRowsFactor20 markRows20 at *
  nlinarith

theorem mark_rows_cached_value20 {n p : Nat} (G : EGraph n) (s : State n) (hp:0<p)
    (j : Nat) (seed : Sampling.Seed p) :
    (markRows20 G (sampleC19 s hp seed j).1 (weightedPaths19 G s).1).1=(markedRows19 G s hp j seed).1 := by
  simp only [markRows20,Costed.filterM_value,mark_cached_sample_value20,markedRows19]

def scoredFamily20 {n : Nat} (G : EGraph n) (seeds : List (Fin n)) (rows : List (Route n×Nat)) (p threshold : Nat) :
    Costed.Run (List (Route n×Nat) × Nat) :=
  let marked:=markRows20 G seeds rows
  let trimmed:=Costed.filterM (cutoffRow19 p threshold marked.1) marked.1
  let score:=sumRows19 trimmed.1
  ((trimmed.1,score.1),marked.2+trimmed.2+score.2+3)

theorem scored_family_rows_value20 {n p : Nat} (G : EGraph n) (s : State n) (hp:0<p)
    (j : Nat) (seed : Sampling.Seed p) :
    (scoredFamily20 G (sampleC19 s hp seed j).1 (weightedPaths19 G s).1 p
      (64*mu s*j*IntegerWeights18.denominator18 n)).1.1=(integerFamily19 G s hp j seed).1 := by
  simp only [scoredFamily20,integerFamily19]
  try dsimp only
  rw [mark_rows_cached_value20,measure_value19,factorial_value19,threshold_value19]

theorem scored_family_score_value20 {n p : Nat} (G : EGraph n) (s : State n) (hp:0<p)
    (j : Nat) (seed : Sampling.Seed p) :
    (scoredFamily20 G (sampleC19 s hp seed j).1 (weightedPaths19 G s).1 p
      (64*mu s*j*IntegerWeights18.denominator18 n)).1.2=(familyScore19 G s hp j seed).1 := by
  change (sumRows19 (scoredFamily20 G (sampleC19 s hp seed j).1 (weightedPaths19 G s).1 p
    (64*mu s*j*IntegerWeights18.denominator18 n)).1.1).1=_
  rw [scored_family_rows_value20]
  rfl

def scoredFamilyBody20 : Expr :=
  .letE (.call 9435 [.var 0,.var 1,.var 2])
    (.letE (.call 9416 [.var 0,.var 4,.var 5])
      (.pair (.var 0) (.call 9410 [.var 0])))

def scoredFamilyFactor20 (P : Program) (n : Nat) : Nat :=
  markRowsFactor20 P n+trimFactor20 P+sumFactor20 P+3*P.length+100

theorem scored_family_eval20 {n : Nat} (P : Program)
    (h0:lookup P 0=some memPairBody) (h9410:lookup P 9410=some sumRowsBody20)
    (h9411:lookup P 9411=some endpointTestBody20) (h9412:lookup P 9412=some endpointScan20)
    (h9413:lookup P 9413=some endpointRowsBody20) (h9414:lookup P 9414=some cutoffRowBody20)
    (h9415:lookup P 9415=some trimScan20) (h9416:lookup P 9416=some trimRowsBody20)
    (h9430:lookup P 9430=some markPointBody20) (h9431:lookup P 9431=some markScan20)
    (h9432:lookup P 9432=some markedSampleBody20) (h9433:lookup P 9433=some markRowBody20)
    (h9434:lookup P 9434=some markRowsScan20) (h9435:lookup P 9435=some markRowsBody20)
    (G : EGraph n) (seeds : List (Fin n)) (rows : List (Route n×Nat)) (p threshold : Nat) :
    BoundedRun P [rowsVal20 rows,edgesVal G,vertexListVal seeds,.nat p,.nat threshold] scoredFamilyBody20
      (.pair (rowsVal20 (scoredFamily20 G seeds rows p threshold).1.1) (.nat (scoredFamily20 G seeds rows p threshold).1.2))
      (scoredFamilyFactor20 P n*(scoredFamily20 G seeds rows p threshold).2) := by
  let marked:=markRows20 G seeds rows
  let trimmed:=Costed.filterM (cutoffRow19 p threshold marked.1) marked.1
  let env0:=[rowsVal20 rows,edgesVal G,vertexListVal seeds,Value.nat p,Value.nat threshold]
  let env1:=rowsVal20 marked.1::env0
  let env2:=rowsVal20 trimmed.1::env1
  obtain ⟨tm,hm,hM⟩:=mark_rows_eval20 P h0 h9430 h9431 h9432 h9433 h9434 G seeds rows
  have am:Evals P env0 [.var 0,.var 1,.var 2] [rowsVal20 rows,edgesVal G,vertexListVal seeds] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have markedRun:=Eval.call am h9435 hm
  obtain ⟨tt,ht,hT⟩:=trim_rows_eval20 P h9410 h9411 h9412 h9413 h9414 h9415 p threshold marked.1
  have aTrim:Evals P env1 [.var 0,.var 4,.var 5] [rowsVal20 marked.1,.nat p,.nat threshold] 16 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have trimmedRun:=Eval.call aTrim h9416 ht
  obtain ⟨ts,hs,hS⟩:=sum_rows_eval20 P h9410 trimmed.1
  have aScore:Evals P env2 [.var 0] [rowsVal20 trimmed.1] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have scoreRun:=Eval.call aScore h9410 hs
  have answer:=Eval.pair (Eval.var (p:=P) (env:=env2) (i:=0) rfl) scoreRun
  refine ⟨(10+tm+P.length+1)+((16+tt+P.length+1)+(1+(3+ts+P.length+1)+1)+1)+1,?_,?_⟩
  · simpa only [scoredFamilyBody20,scoredFamily20,marked,trimmed,env0,env1,env2] using Eval.letE markedRun (Eval.letE trimmedRun answer)
  · unfold scoredFamilyFactor20 scoredFamily20
    dsimp only [marked,trimmed] at *
    nlinarith

def familyEntries20 : Program := [(9433,markRowBody20),(9434,markRowsScan20),(9435,markRowsBody20),(9436,scoredFamilyBody20)]
def familyProgram20 : Program := markProgram20++familyEntries20

theorem scored_family_closed_eval20 {n : Nat} (G : EGraph n) (seeds : List (Fin n))
    (rows : List (Route n×Nat)) (p threshold : Nat) :
    BoundedRun familyProgram20 [rowsVal20 rows,edgesVal G,vertexListVal seeds,.nat p,.nat threshold] scoredFamilyBody20
      (.pair (rowsVal20 (scoredFamily20 G seeds rows p threshold).1.1) (.nat (scoredFamily20 G seeds rows p threshold).1.2))
      (scoredFamilyFactor20 familyProgram20 n*(scoredFamily20 G seeds rows p threshold).2) :=
  scored_family_eval20 familyProgram20 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl G seeds rows p threshold

end SmallDiameterColoring.D3C65.SamplingRAM20
