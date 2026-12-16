import SmallDiameterColoring.C65GainRuleCatalog21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Parameters18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open OrdinaryControl20
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def selectRuleFee21 {n : Nat} (s : Flat19 n) (D E : Nat) : Nat :=
  (selectRuleProgram21.length+1)*(gainFindB1Fee20 s D+pathFindFee21 s E+classFindFee21 s E)+3*selectRuleProgram21.length+300

theorem rule_select_execution21 {n : Nat} (s : Flat19 n) (D E : Nat)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3)
    (hD:D=delta18 (mu (encodedState (decode19 s))))
    (hE:E=longThreshold18 (mu (encodedState (decode19 s)))) :
    BoundedRun selectRuleProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat D,.nat E] selectRuleBody21
      (ruleOptionVal21 (selectRule18 (decode19 s))) (selectRuleFee21 s D E) := by
  let p:=selectRuleProgram21
  let env:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat D,.nat E]
  let env1:=Value.nil::env
  let env2:=Value.nil::env1
  let b:=findB1Gain18 (decode19 s) D
  let r:=pathFindSource21 (decode19 s) E
  let c:=classFindSource21 (decode19 s) E
  obtain ⟨tb,eb,bCost⟩:=gain_find_b1_execution20 s D hl ht bound
  obtain ⟨ub,fb,ubCost⟩:=eval_transport20 selector_preserves_b1_21 eb
  have ba:Evals p env [.var 0,.var 1,.var 2,.var 3] [.nat n,stateVal s.domains,pairsVal s.tables,.nat D] 15 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env))))
  have bc:BoundedRun p env (.call 9650 [.var 0,.var 1,.var 2,.var 3]) (vertexOptionVal15 b)
      ((p.length+1)*gainFindB1Fee20 s D+p.length+16) := by
    refine ⟨15+ub+p.length+1,Eval.call ba (show lookup p 9650=some gainFindB1Body20 from rfl) fb,?_⟩
    have paid:=ubCost.trans (Nat.mul_le_mul_left (p.length+1) bCost)
    omega
  obtain ⟨tr,er,rCost⟩:=path_find_execution21 s E hl ht bound
  rw [path_find_source21] at er
  obtain ⟨ur,fr,urCost⟩:=eval_transport20 selector_preserves_path21 er
  have ra:Evals p env1 [.var 1,.var 2,.var 3,.var 5] [.nat n,stateVal s.domains,pairsVal s.tables,.nat E] 20 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1))))
  have rc:BoundedRun p env1 (.call 11009 [.var 1,.var 2,.var 3,.var 5]) (vertexOptionVal15 r)
      ((p.length+1)*pathFindFee21 s E+p.length+21) := by
    refine ⟨20+ur+p.length+1,Eval.call ra (show lookup p 11009=some pathFindBody21 from rfl) fr,?_⟩
    have paid:=urCost.trans (Nat.mul_le_mul_left (p.length+1) rCost)
    omega
  obtain ⟨tc,ec,cCost⟩:=class_find_execution21 s hl bound E
  obtain ⟨uc,fc,ucCost⟩:=eval_transport20 selector_preserves_class21 ec
  have ca:Evals p env2 [.var 2,.var 3,.var 4,.var 6] [.nat n,stateVal s.domains,pairsVal s.tables,.nat E] 24 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env2))))
  have cc:BoundedRun p env2 (.call 11046 [.var 2,.var 3,.var 4,.var 6]) (classRuleOptionVal21 c)
      ((p.length+1)*classFindFee21 s E+p.length+25) := by
    refine ⟨24+uc+p.length+1,Eval.call ca (show lookup p 11046=some classFindBody21 from rfl) fc,?_⟩
    have paid:=ucCost.trans (Nat.mul_le_mul_left (p.length+1) cCost)
    omega
  have classStage:=class_rule_stage_execution21 p env2 _ c _ cc
  have pathStage:=vertex_rule_stage_execution21 p env1 _ selectClassStage21 1 (fun v : Fin n => Rule18.path v)
    (fun _ => rfl) r (c.map (fun xyh : Fin n×Fin n×Palette => Rule18.b4 xyh.1 xyh.2.1 xyh.2.2)) _ _ rc classStage
  obtain ⟨t,ev,paid⟩:=vertex_rule_stage_execution21 p env _ selectPathStage21 0 (fun v : Fin n => Rule18.b1 v)
    (fun _ => rfl) b ((r.map Rule18.path).or (c.map (fun xyh : Fin n×Fin n×Palette => Rule18.b4 xyh.1 xyh.2.1 xyh.2.2))) _ _ bc pathStage
  refine ⟨t,?_,?_⟩
  · have source:((b.map Rule18.b1).or ((r.map Rule18.path).or (c.map (fun xyh => Rule18.b4 xyh.1 xyh.2.1 xyh.2.2))))=
        selectRule18 (decode19 s) := by
      rw [←staged_rule_source21]
      simp only [stagedRule21,b,r,c,hD,hE]
    rw [source] at ev
    exact ev
  · unfold selectRuleFee21
    dsimp only [p] at paid
    simp only [Nat.size_zero,Nat.size_one] at paid
    nlinarith

end SmallDiameterColoring.D3C65.Gain.Physical21
