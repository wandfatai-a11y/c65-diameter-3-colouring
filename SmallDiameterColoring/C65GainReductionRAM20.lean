import SmallDiameterColoring.C65GainTerminalPrimitives20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.SAT SIM14.Propagation SIM14.Catalog20 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gainReduceUnit20 (n T : Nat) : Nat := cellFee20 n*(T+1)+gainClauseFee20 n+3*gainTerminalProgram20.length+100

theorem gain_reduce_scan_execution20 {n : Nat} (s : Flat19 n) (hs : s.domains.length≤3*n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (ms : List (ClosureMove n)) :
    BoundedRun gainTerminalProgram20 [stateVal s.domains,pairsVal s.tables,quadListVal19 ms] gainReduceScanBody20
      (formulaVal (reduceFlat20 s ms)) ((ms.length+1)*gainReduceUnit20 n s.tables.length) := by
  let p:=gainTerminalProgram20
  induction ms with
  | nil =>
    refine ⟨7,?_,?_⟩
    · simpa only [gainReduceScanBody20,reduceFlat20,Nat.size_one] using
        (Eval.ite_pos (no:=Expr.letE (.call 9610 [.var 1,.fst (.var 2)])
          (.letE (.call 9612 [.var 1,.var 2,.snd (.var 3)])
            (.ite (.var 1) (.letE (.call 9611 [.var 2,.var 3,.fst (.var 4)]) (.pair (.var 0) (.var 1))) (.var 0))))
          (by decide : (1:Nat)≠0)
          (Eval.isnil_nil (Eval.var (p:=p) (env:=[stateVal s.domains,pairsVal s.tables,quadListVal19 ([]:List (ClosureMove n))]) (i:=2) rfl)) (Eval.nil _))
    · simp only [List.length_nil,Nat.zero_add,Nat.one_mul]
      unfold gainReduceUnit20
      omega
  | cons m ms ih =>
    obtain ⟨th,head,hCost⟩:=cell_execution20 s bound m
    obtain ⟨tr,rec,rCost⟩:=ih
    let testVal:=(tableQueryC19 s m.1 m.2.2.1 m.2.1 m.2.2.2).1
    let env0:=[stateVal s.domains,pairsVal s.tables,quadListVal19 (m::ms)]
    let env1:=boolVal testVal::env0
    let env2:=formulaVal (reduceFlat20 s ms)::env1
    have headArgs : Evals p env0 [.var 1,.fst (.var 2)] [pairsVal s.tables,quadVal19 m] 9 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
    have callHead:=Eval.call headArgs (show lookup p 9610=some tableCellBody20 from rfl) head
    have recArgs : Evals p env1 [.var 1,.var 2,.snd (.var 3)] [stateVal s.domains,pairsVal s.tables,quadListVal19 ms] 14 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)))
    have callRec:=Eval.call recArgs (show lookup p 9612=some gainReduceScanBody20 from rfl) rec
    have post : ∃t,Eval p env2
        (.ite (.var 1) (.letE (.call 9611 [.var 2,.var 3,.fst (.var 4)]) (.pair (.var 0) (.var 1))) (.var 0))
        (formulaVal (reduceFlat20 s (m::ms))) t ∧ t≤gainClauseFee20 n+p.length+27 := by
      have cond : Eval p env2 (.var 1) (boolVal testVal) 2 := Eval.var rfl
      cases h:testVal with
      | false =>
        change (tableQueryC19 s m.1 m.2.2.1 m.2.1 m.2.2.2).1=false at h
        have tested : Eval p env2 (.var 1) (.nat 0) 2:=by simpa only [testVal,h,boolVal] using cond
        refine ⟨4,?_,by omega⟩
        simpa only [reduceFlat20,h,Bool.false_eq_true,↓reduceIte] using
          (Eval.ite_zero (yes:=.letE (.call 9611 [.var 2,.var 3,.fst (.var 4)]) (.pair (.var 0) (.var 1))) tested (Eval.var (p:=p) (env:=env2) (i:=0) rfl))
      | true =>
        change (tableQueryC19 s m.1 m.2.2.1 m.2.1 m.2.2.2).1=true at h
        have tested : Eval p env2 (.var 1) (.nat 1) 2:=by simpa only [testVal,h,boolVal] using cond
        obtain ⟨tc,clause,cCost⟩:=gain_clause_execution20 s hs m
        have clauseArgs : Evals p env2 [.var 2,.var 3,.fst (.var 4)]
            [stateVal s.domains,pairsVal s.tables,quadVal19 m] 17 :=
          Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _)))
        have callClause:=Eval.call clauseArgs (show lookup p 9611=some gainClauseBody20 from rfl) clause
        have returned : Eval p (clauseVal (clauseFlat20 s m)::env2) (.pair (.var 0) (.var 1))
            (formulaVal (clauseFlat20 s m::reduceFlat20 s ms)) 4 := Eval.pair (Eval.var rfl) (Eval.var rfl)
        have run:=Eval.ite_pos (no:=.var 0) (by decide : (1:Nat)≠0) tested (Eval.letE callClause returned)
        refine ⟨2+((17+tc+p.length+1)+4+1)+Nat.size 1+1,?_,?_⟩
        · simpa only [reduceFlat20,h,↓reduceIte] using run
        · norm_num only [Nat.size_one];omega
    obtain ⟨tp,post,pCost⟩:=post
    have test : Eval p env0 (.isnil (.var 2)) (.nat 0) 4 := Eval.isnil_pair (Eval.var rfl)
    have run:=Eval.ite_zero (yes:=.nil) test (Eval.letE callHead (Eval.letE callRec post))
    refine ⟨4+((9+th+p.length+1)+(14+tr+p.length+1+tp+1)+1)+1,?_,?_⟩
    · exact run
    · simp only [List.length_cons]
      unfold gainReduceUnit20 at rCost ⊢
      nlinarith

theorem terminal_catalog_preserves_generator20 : PreservesLookup20 completeClosureProgram19 gainTerminalProgram20 := by
  intro label body found
  have a:=append_preserves_lookup20 completeClosureProgram19
    [(9600,witnessBody20),(9601,findMatchingBody20),(9602,preferredBody20),(9603,adjacencyBody20)] label body found
  have b:=append_preserves_lookup20 supportProgram20 shadowExtra20 label body a
  have c:=append_preserves_lookup20 shadowProgram20 [(9607,preferredTotalBody20)] label body b
  have d:=append_preserves_lookup20 gainSupportProgram20 reductionProgram15 label body c
  exact append_preserves_lookup20 (gainSupportProgram20++reductionProgram15) gainTerminalExtra20 label body d

theorem gain_reduce_unit_polynomial20 (n T : Nat) (ht : T≤9*n*n) :
    gainReduceUnit20 n T≤1000000000*(gainTerminalProgram20.length+1)*(n+10)^6 := by
  unfold gainReduceUnit20 cellFee20 gainClauseFee20 viewTime15 memFactor eqBudget
  generalize gainTerminalProgram20.length=P
  have mono :
      (3*(P+2*(1+(2*(n+3)+2)^3)+100)*(3*n+1))+0≤(3*(P+2*(1+(2*(n+3)+2)^3)+100)*(3*n+1))+0 := le_refl _
  calc
    _≤(P+2*(1+(2*(3*n+3)+2)^3)+100+4*(1+(3*(3*n+3)+1)^3)+P+100)*(9*n*n+1)+
      (2*(3*((P+2*(1+(2*(n+3)+2)^3)+100)*(3*n+1))+3*P+300)+4*P+30000)+3*P+100 := by
        gcongr
    _≤1000000000*(P+1)*(n+10)^6 := by ring_nf;omega

theorem gain_reduction_execution20 {n : Nat} (s : Flat19 n) (hs : s.domains.length≤3*n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (ht : s.tables.length≤9*n*n) :
    ∃ticks,Eval gainTerminalProgram20 [.nat n,stateVal s.domains,pairsVal s.tables] gainReduceBody20
      (formulaVal (reduceGain (decode19 s))) ticks ∧
      ticks≤1000000000000*(gainTerminalProgram20.length+1)*(n+10)^10 := by
  let p:=gainTerminalProgram20
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables]
  let env1:=quadListVal19 (closureMoves n)::env0
  obtain ⟨tg,generator,gCost⟩:=eval_transport20 terminal_catalog_preserves_generator20 (candidates_execution19 n)
  obtain ⟨ts,scan,sCost⟩:=gain_reduce_scan_execution20 s hs bound (closureMoves n)
  have gArgs : Evals p env0 [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have callGen:=Eval.call gArgs (show lookup p 9007=some candidatesBody19 from rfl) generator
  have scanArgs : Evals p env1 [.var 2,.var 3,.var 0]
      [stateVal s.domains,pairsVal s.tables,quadListVal19 (closureMoves n)] 12 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have callScan:=Eval.call scanArgs (show lookup p 9612=some gainReduceScanBody20 from rfl) scan
  have run:=Eval.letE callGen callScan
  refine ⟨3+tg+p.length+1+(12+ts+p.length+1)+1,?_,?_⟩
  · simpa only [gainReduceBody20,reduce_flat_source20] using run
  · have gen:=gCost.trans (Nat.mul_le_mul_left (p.length+1) (candidates_polynomial19 n))
    rw [closureMoves_length] at sCost
    have scanned:=sCost.trans (Nat.mul_le_mul_left (9*n*n+1) (gain_reduce_unit_polynomial20 n s.tables.length ht))
    have num : (p.length+1)*(100000*(n+3)^5)+(9*n*n+1)*(1000000000*(p.length+1)*(n+10)^6)+2*p.length+18≤
        1000000000000*(p.length+1)*(n+10)^10 := by
      generalize p.length=P
      ring_nf
      omega
    dsimp only [p] at gen num ⊢
    omega

end SmallDiameterColoring.D3C65.Gain.Physical20
