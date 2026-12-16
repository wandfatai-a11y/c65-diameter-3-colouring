import SmallDiameterColoring.C65GainB1Source20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- [n,domains,tables,v,c]. This child uses Gain closure over all table cells.
def gainChildBody20 : Expr := .letE (.call 16 [.pair (.var 3) (.var 4),.var 1])
  (.letE (.call 9008 [.var 1,.var 3,.var 0]) (.pair (.var 0) (.var 4)))

def gainB1ChildrenBody20 : Expr := .letE (.call 9648 [.var 0,.var 1,.var 2,.var 3,.lit 0])
  (.letE (.call 9648 [.var 1,.var 2,.var 3,.var 4,.lit 1])
    (.letE (.call 9648 [.var 2,.var 3,.var 4,.var 5,.lit 2])
      (.pair (.var 2) (.pair (.var 1) (.pair (.var 0) .nil)))))

def gainFindB1Body20 : Expr := .letE (.call 9606 [.var 0,.var 2])
  (.call 24 [.var 0,.var 2,.var 4,.var 1])

def gainB1Extra20 : Program :=
  [(14,muScanBody),(16,assignedBody),(20,ternaryBody15),(21,degreeScanBody15),(22,degreeBody15),
   (23,findB1ScanBody15),(24,findB1Body15),(9648,gainChildBody20),(9649,gainB1ChildrenBody20),(9650,gainFindB1Body20)]
def gainB1Program20 : Program := ordinaryQuotientProgram20++gainB1Extra20

theorem gain_b1_preserves_closure20 : PreservesLookup20 completeClosureProgram19 gainB1Program20 := by
  intro label body found
  exact append_preserves_lookup20 ordinaryQuotientProgram20 gainB1Extra20 label body
    (ordinary_quotient_preserves_merge20 label body (merge_preserves_closure20 label body found))

def gainChildFee20 {n : Nat} (s : Flat19 n) : Nat :=
  assignedFactor gainB1Program20 (n+3)*(s.domains.length+1)+
    (gainB1Program20.length+1)*1000000000000*(n+3)^8+2*gainB1Program20.length+100

theorem gain_child_execution20 {n : Nat} (s : Flat19 n) (v : Fin n) (c : Color)
    (hl : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun gainB1Program20 [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val,.nat c.val]
      gainChildBody20 (flatValue20 (childC19 s v c).1) (gainChildFee20 s) := by
  let code:=gainB1Program20
  let pinned:=(pinC19 s v c).1
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val,.nat c.val]
  let env1:=stateVal pinned.domains::env0
  let env2:=stateVal (closeC19 pinned).1.domains::env1
  obtain ⟨ta,assigned,aCost⟩:=assigned_source_execution code (show lookup code 16=some assignedBody from rfl) s.domains v c
  rw [←gain_pin_domains_assigned20] at assigned
  have aArgs : Evals code env0 [.pair (.var 3) (.var 4),.var 1] [pairVal (indexPair (v,c)),stateVal s.domains] 15 :=
    Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have aCall:=Eval.call aArgs (show lookup code 16=some assignedBody from rfl) assigned
  have pinShape:=pin_shape_cost19 s v c
  obtain ⟨tc,closed,cCost⟩:=complete_closure_RAM19 pinned (by simpa only [pinShape.2.1] using bound)
    (pinShape.1.trans hl) (by simpa only [pinShape.2.1] using ht)
  obtain ⟨tu,lifted,uCost⟩:=eval_transport20 gain_b1_preserves_closure20 closed
  have cArgs : Evals code env1 [.var 1,.var 3,.var 0] [.nat n,pairsVal pinned.tables,stateVal pinned.domains] 11 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have cCall:=Eval.call cArgs (show lookup code 9008=some completeCloseBody19 from rfl) lifted
  have returned : Eval code env2 (.pair (.var 0) (.var 4)) (flatValue20 (childC19 s v c).1) 7 := by
    change Eval code env2 (.pair (.var 0) (.var 4))
      (.pair (stateVal (closeC19 pinned).1.domains) (pairsVal (closeC19 pinned).1.tables)) 7
    rw [close_tables19]
    exact Eval.pair (Eval.var rfl) (Eval.var rfl)
  have paid:=uCost.trans (Nat.mul_le_mul_left (code.length+1) cCost)
  rw [←Nat.mul_assoc] at paid
  refine ⟨(15+ta+code.length+1)+((11+tu+code.length+1)+7+1)+1,
    Eval.letE aCall (Eval.letE cCall returned),?_⟩
  unfold gainChildFee20
  dsimp only [code] at *
  omega

theorem gain_child_polynomial20 {n : Nat} (s : Flat19 n) (hl : s.domains.length≤3*n) :
    gainChildFee20 s≤10^20*(n+10)^12 := by
  have len : gainB1Program20.length=114:=rfl
  have expanded : gainChildFee20 s≤assignedFactor gainB1Program20 (n+3)*(3*n+1)+115*1000000000000*(n+3)^8+2*114+100 := by
    unfold gainChildFee20
    rw [len]
    gcongr
  apply expanded.trans
  unfold assignedFactor eqBudget
  rw [len]
  ring_nf
  omega

theorem gain_child_shape20 {n : Nat} (s : Flat19 n) (v : Fin n) (c : Color) :
    (childC19 s v c).1.domains.Sublist s.domains ∧ (childC19 s v c).1.tables=s.tables := by
  have pinned : (pinC19 s v c).1.domains.Sublist s.domains := by
    rw [gain_pin_domains_assigned20]
    exact List.filter_sublist
  refine ⟨(close_domains_sublist20 (pinC19 s v c).1).trans pinned,?_⟩
  exact (close_tables19 (pinC19 s v c).1).trans (pin_shape_cost19 s v c).2.1

end SmallDiameterColoring.D3C65.Gain.Physical20
