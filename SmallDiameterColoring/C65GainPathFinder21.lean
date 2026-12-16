import SmallDiameterColoring.C65GainPathTargetCosts21
import SmallDiameterColoring.C65GainRuleData21
import SmallDiameterColoring.C65OrdinaryB3Scan20

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def pathCountBody21 : Expr := .letE (.call 11005 [.var 0,.var 1,.var 2,.var 3]) (.call 287 [.var 0])
def pathEligibleContext21 {n : Nat} (s : Flat19 n) (E : Nat) : Value :=
  listVal [.nat n,stateVal s.domains,pairsVal s.tables,.nat E]
def pathEligibleBody21 : Expr := andExpr (.call 20 [contextField 1,.var 0])
  (.bin .le (contextField 3) (.call 11006 [contextField 0,contextField 1,contextField 2,.var 0]))
def pathEligibleFilter21 : Expr := filterLoopBody 11008 11007
def pathFindBody21 : Expr := .letE (.call 101 [.var 0])
  (.letE (.call 11008 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4]]) firstVertexBody20)
def pathFindEntries21 : Program := [(11006,pathCountBody21),(11007,pathEligibleBody21),
  (11008,pathEligibleFilter21),(11009,pathFindBody21)]
def pathFindProgram21 : Program := pathTargetsProgram21++pathFindEntries21

def pathCountFee21 {n : Nat} (s : Flat19 n) : Nat :=
  (pathFindProgram21.length+1)*gainPathTargetsFee21 s+
    lengthFactor pathFindProgram21 n*(n+1)+2*pathFindProgram21.length+100

theorem path_count_execution21 {n : Nat} (s : Flat19 n) (v : Fin n)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun pathFindProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val]
      pathCountBody21 (.nat (pathTargetsList21 s v).length) (pathCountFee21 s) := by
  let p:=pathFindProgram21;let env:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val]
  let targets:=pathTargetsList21 s v
  obtain ⟨tt,ev,tCost⟩:=gain_path_targets_execution21 s v hl ht bound
  obtain ⟨tu,transported,uCost⟩:=eval_append20 pathFindEntries21 ev
  have args:Evals p env [.var 0,.var 1,.var 2,.var 3]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val] 15 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env))))
  have tc:=Eval.call args (show lookup p 11005=some pathTargetsGainBody21 from rfl) transported
  let env1:=natsVal (targets.map Fin.val)::env
  have lenRun:=length_body_execution p (show lookup p 287=some lengthBody from rfl) (targets.map (fun v => Value.nat v.val))
  have la:Evals p env1 [.var 0] [listVal (targets.map (fun v => Value.nat v.val))] 3 := by
    simpa only [natsVal,List.map_map,Function.comp_def] using
      Evals.cons (Eval.var (p:=p) (env:=env1) (i:=0) rfl) (Evals.nil env1)
  have lc:=Eval.call la (show lookup p 287=some lengthBody from rfl) lenRun
  have paid:=uCost.trans (Nat.mul_le_mul_left (p.length+1) tCost)
  have lengthPaid:lengthTime p (targets.map (fun v => Value.nat v.val)).length≤lengthFactor p n*(n+1) := by
    apply (lengthTime_bound p _).trans
    simp only [List.length_map]
    unfold lengthFactor Arithmetic.scalarCeiling
    have hlen:=path_targets_length21 s v
    dsimp only [targets]
    gcongr
  refine ⟨(15+tu+p.length+1)+(3+lengthTime p (targets.map (fun v => Value.nat v.val)).length+p.length+1)+1,?_,?_⟩
  · simpa only [pathCountBody21,List.length_map,targets] using Eval.letE tc lc
  · unfold pathCountFee21
    dsimp only [p] at *
    omega

def pathEligibleFee21 {n : Nat} (s : Flat19 n) (E : Nat) : Nat :=
  ternaryTime15 pathFindProgram21 n+pathCountFee21 s+thresholdTariff15 n E+2*pathFindProgram21.length+100

theorem path_eligible_execution21 {n : Nat} (s : Flat19 n) (E : Nat) (v : Fin n)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun pathFindProgram21 [.nat v.val,pathEligibleContext21 s E] pathEligibleBody21
      (boolVal (decide (Ternary s.domains v ∧ E≤(pathTargetsList21 s v).length))) (pathEligibleFee21 s E) := by
  let p:=pathFindProgram21;let env:=[Value.nat v.val,pathEligibleContext21 s E]
  obtain ⟨tt,et,hT⟩:=ternary_body_execution15 p rfl rfl s.domains hl v
  have ta:Evals p env [contextField 1,.var 0] [stateVal s.domains,.nat v.val] 8 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.var rfl) (Evals.nil env))
  have tc:BoundedRun p env (.call 20 [contextField 1,.var 0]) (boolVal (ternaryC s.domains v).1)
      (ternaryTime15 p n+p.length+9) := ⟨_,Eval.call ta (show lookup p 20=some ternaryBody15 from rfl) et,by omega⟩
  obtain ⟨tl,el,hL⟩:=path_count_execution21 s v hl ht bound
  have ca:Evals p env [contextField 0,contextField 1,contextField 2,.var 0]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val] 18 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.var rfl) (Evals.nil env))))
  have cc:=Eval.call ca (show lookup p 11006=some pathCountBody21 from rfl) el
  have scalar:=threshold_scalar_bound20 n E _ (path_targets_length21 s v)
  have compare:BoundedRun p env (.bin .le (contextField 3) (.call 11006 [contextField 0,contextField 1,contextField 2,.var 0]))
      (boolVal (decide (E≤(pathTargetsList21 s v).length))) (pathCountFee21 s+p.length+25+thresholdTariff15 n E) := by
    have left:Eval p env (contextField 3) (.nat E) 6 := Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))
    refine ⟨6+(18+tl+p.length+1)+scalarCost .le E (pathTargetsList21 s v).length,?_,by omega⟩
    simpa only [boolVal,evalOp,decide_eq_true_eq] using Eval.bin .le left cc
  obtain ⟨t,run,paid⟩:=SamplingRAM20.and_eval20 tc compare
  have value:((ternaryC s.domains v).1 && decide (E≤(pathTargetsList21 s v).length))=
      decide (Ternary s.domains v ∧ E≤(pathTargetsList21 s v).length) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,ternaryC_result,decide_eq_true_eq]
  refine ⟨t,?_,?_⟩
  · simpa only [pathEligibleBody21,value] using run
  · unfold pathEligibleFee21;dsimp only [p] at paid;omega

def pathEligibleFilterFee21 {n : Nat} (s : Flat19 n) (E k : Nat) : Nat :=
  loopFactor pathFindProgram21 (pathEligibleFee21 s E)*(5*k+1)

theorem path_eligible_filter_execution21 {n : Nat} (s : Flat19 n) (E : Nat) (vs : List (Fin n))
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun pathFindProgram21 [natsVal (vs.map Fin.val),pathEligibleContext21 s E] pathEligibleFilter21
      (natsVal ((vs.filter (fun v => decide (Ternary s.domains v ∧ E≤(pathTargetsList21 s v).length))).map Fin.val))
      (pathEligibleFilterFee21 s E vs.length) := by
  let p:=pathFindProgram21
  let f:=fun v : Fin n => (decide (Ternary s.domains v ∧ E≤(pathTargetsList21 s v).length),1)
  obtain ⟨t,ev,paid⟩:=filter_loop_execution p 11008 11007 pathEligibleBody21 rfl rfl
    (fun v : Fin n => Value.nat v.val) f vs (pathEligibleContext21 s E) (pathEligibleFee21 s E)
    (fun v _ => by simpa only [f,Nat.mul_one] using path_eligible_execution21 s E v hl ht bound)
  have count:=Costed.filterM_bound f vs 1 (by intro v hv;rfl)
  refine ⟨t,?_,?_⟩
  · simpa only [pathEligibleFilter21,Costed.filterM_value,f,natsVal,List.map_map,Function.comp_def] using ev
  · exact paid.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f vs).2≤5*vs.length+1))

def pathFindFee21 {n : Nat} (s : Flat19 n) (E : Nat) : Nat :=
  Arithmetic.rangeTime pathFindProgram21 n+pathEligibleFilterFee21 s E n+2*pathFindProgram21.length+100

theorem path_find_execution21 {n : Nat} (s : Flat19 n) (E : Nat)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun pathFindProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat E] pathFindBody21
      (vertexOptionVal15 (pathFind21 s E)) (pathFindFee21 s E) := by
  let p:=pathFindProgram21;let env:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat E]
  let vs:=List.finRange n;let env1:=natsVal (vs.map Fin.val)::env
  let found:=vs.filter (fun v => decide (Ternary s.domains v ∧ E≤(pathTargetsList21 s v).length))
  have range:=Arithmetic.range_body_execution p rfl rfl n
  have rc:Eval p env (.call 101 [.var 0]) (natsVal (vs.map Fin.val)) (3+Arithmetic.rangeTime p n+p.length+1) := by
    simpa only [vs,←List.map_coe_finRange n,List.map_map,Function.comp_def,natsVal]
      using Eval.call (Evals.cons (Eval.var (p:=p) (env:=env) (i:=0) rfl) (Evals.nil env))
        (show lookup p 101=some Arithmetic.rangeBody from rfl) range
  obtain ⟨tf,ef,hF⟩:=path_eligible_filter_execution21 s E vs hl ht bound
  have args:Evals p env1 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4]]
      [natsVal (vs.map Fin.val),pathEligibleContext21 s E] 23 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env1))))) (Evals.nil env1))
  have fc:=Eval.call args (show lookup p 11008=some pathEligibleFilter21 from rfl) ef
  obtain ⟨tt,et,hT⟩:=first_vertex_execution20 p found env1
  have et' : Eval p (natsVal (found.map Fin.val)::env1) firstVertexBody20 (vertexOptionVal15 found.head?) tt := by
    simpa only [natsVal,List.map_map,Function.comp_def] using et
  refine ⟨(3+Arithmetic.rangeTime p n+p.length+1)+(23+tf+p.length+1)+tt+2,?_,?_⟩
  · simpa only [pathFindBody21,pathFind21,find_filter_head20,found,vs,Nat.add_assoc,natsVal,List.map_map,Function.comp_def]
      using Eval.letE rc (Eval.letE fc et')
  · simp only [vs,List.length_finRange] at hF
    unfold pathFindFee21;dsimp only [p] at *;omega

end SmallDiameterColoring.D3C65.Gain.Physical21
