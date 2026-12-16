import SmallDiameterColoring.C65GainRuleSelector21
import SmallDiameterColoring.C65OrdinaryComputedBounds20

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Parameters18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open SIM14.Arithmetic SIM14.Parameters Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem gain_mu_source21 {n : Nat} (s : Flat19 n) :
    mu s.domains=mu (encodedState (decode19 s)) := by
  unfold mu
  apply List.countP_congr
  intro u member
  simp only [gain_ternary_source20]

def computedRuleBody21 : Expr := .letE (.call 15 [.var 1,.var 0])
  (.letE (.call 9338 [.var 0])
    (.letE (.call 9339 [.var 1]) (.call 11050 [.var 3,.var 4,.var 5,.var 1,.var 0])))
def computedRuleEntries21 : Program := [(15,muBody),(104,logBody),(9333,sqrtLoopBody20),
  (9334,sqrtBody20),(9338,deltaExpr20),(9339,longExpr20),(11051,computedRuleBody21)]
def computedRuleProgram21 : Program := selectRuleProgram21++computedRuleEntries21

def computedRuleFee21 {n : Nat} (s : Flat19 n) : Nat :=
  muTime computedRuleProgram21 n+deltaTime20 computedRuleProgram21 (mu s.domains)+
    longTime20 computedRuleProgram21 (mu s.domains)+
    (computedRuleProgram21.length+1)*selectRuleFee21 s (delta18 (mu s.domains)) (longThreshold18 (mu s.domains))+
    4*computedRuleProgram21.length+100

theorem computed_rule_execution21 {n : Nat} (s : Flat19 n)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun computedRuleProgram21 [.nat n,stateVal s.domains,pairsVal s.tables] computedRuleBody21
      (ruleOptionVal21 (selectRule18 (decode19 s))) (computedRuleFee21 s) := by
  let p:=computedRuleProgram21;let m:=mu s.domains
  let env:=[Value.nat n,stateVal s.domains,pairsVal s.tables]
  let env1:=Value.nat m::env
  let env2:=Value.nat (delta18 m)::env1
  let env3:=Value.nat (longThreshold18 m)::env2
  obtain ⟨tm,em,bm⟩:=mu_source_execution p rfl rfl rfl rfl s.domains hl
  rw [(muC_spec s.domains).1] at em
  have ma:Evals p env [.var 1,.var 0] [stateVal s.domains,.nat n] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env))
  have mc:=Eval.call ma (show lookup p 15=some muBody from rfl) em
  obtain ⟨td,ed,bd⟩:=delta_execution20 p rfl rfl rfl m
  have da:Evals p env1 [.var 0] [.nat m] 3 := Evals.cons (Eval.var rfl) (Evals.nil env1)
  have dc:=Eval.call da (show lookup p 9338=some deltaExpr20 from rfl) ed
  obtain ⟨te,ee,be⟩:=long_execution20 p rfl rfl rfl m
  have ea:Evals p env2 [.var 1] [.nat m] 4 := Evals.cons (Eval.var rfl) (Evals.nil env2)
  have ec:=Eval.call ea (show lookup p 9339=some longExpr20 from rfl) ee
  have hD:delta18 m=delta18 (mu (encodedState (decode19 s))) := by simpa only [m] using congrArg delta18 (gain_mu_source21 s)
  have hE:longThreshold18 m=longThreshold18 (mu (encodedState (decode19 s))) := by simpa only [m] using congrArg longThreshold18 (gain_mu_source21 s)
  obtain ⟨ts,es,bs⟩:=rule_select_execution21 s (delta18 m) (longThreshold18 m) hl ht bound hD hE
  obtain ⟨tu,lifted,uCost⟩:=eval_append20 computedRuleEntries21 es
  have sa:Evals p env3 [.var 3,.var 4,.var 5,.var 1,.var 0]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat (delta18 m),.nat (longThreshold18 m)] 24 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env3)))))
  have sc:=Eval.call sa (show lookup p 11050=some selectRuleBody21 from rfl) lifted
  have paid:=uCost.trans (Nat.mul_le_mul_left (p.length+1) bs)
  refine ⟨(6+tm+p.length+1)+((3+td+p.length+1)+((4+te+p.length+1)+(24+tu+p.length+1)+1)+1)+1,?_,?_⟩
  · exact Eval.letE mc (Eval.letE dc (Eval.letE ec sc))
  · unfold computedRuleFee21
    dsimp only [p,m] at *
    omega

end SmallDiameterColoring.D3C65.Gain.Physical21
