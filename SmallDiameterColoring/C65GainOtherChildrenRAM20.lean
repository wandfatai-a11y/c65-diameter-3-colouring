import SmallDiameterColoring.C65GainB1RAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gainShortChildBody20 : Expr := .letE (.call 3 [.pair (.var 3) (.var 4),.var 1])
  (.letE (.call 9008 [.var 1,.var 3,.var 0]) (.pair (.var 0) (.var 4)))

-- The two assignments occur before the single closure, exactly as twoChildC19.
-- This matters on rejected inputs: no confluence assumption is made.
-- [n,domains,tables,u,v,a,b]
def gainTwoChildBody20 : Expr := .letE (.call 16 [.pair (.var 3) (.var 5),.var 1])
  (.letE (.call 16 [.pair (.var 5) (.var 7),.var 0])
    (.letE (.call 9008 [.var 2,.var 4,.var 0]) (.pair (.var 0) (.var 5))))

def gainOtherChildrenExtra20 : Program := [(9651,gainShortChildBody20),(9652,gainTwoChildBody20)]
def gainOtherChildrenProgram20 : Program := gainB1Program20++gainOtherChildrenExtra20

theorem gain_other_children_preserves_closure20 : PreservesLookup20 completeClosureProgram19 gainOtherChildrenProgram20 := by
  intro label body found
  exact append_preserves_lookup20 gainB1Program20 gainOtherChildrenExtra20 label body
    (gain_b1_preserves_closure20 label body found)

def gainShortChildFee20 {n : Nat} (s : Flat19 n) : Nat :=
  eraseFactor gainOtherChildrenProgram20 (n+3)*(s.domains.length+1)+
    (gainOtherChildrenProgram20.length+1)*1000000000000*(n+3)^8+2*gainOtherChildrenProgram20.length+100

theorem gain_short_child_execution20 {n : Nat} (s : Flat19 n) (v : Fin n) (c : Color)
    (hl : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun gainOtherChildrenProgram20 [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val,.nat c.val]
      gainShortChildBody20 (flatValue20 (shortChildC19 s v c).1) (gainShortChildFee20 s) := by
  let code:=gainOtherChildrenProgram20
  let erased:=(eraseC19 s v c).1
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val,.nat c.val]
  let env1:=stateVal erased.domains::env0
  let env2:=stateVal (closeC19 erased).1.domains::env1
  obtain ⟨te,eraseRun,eCost⟩:=erase_source_execution code rfl rfl s.domains v c
  rw [(eraseC_spec s.domains v c).2] at eCost
  have eArgs : Evals code env0 [.pair (.var 3) (.var 4),.var 1] [pairVal (indexPair (v,c)),stateVal s.domains] 15 :=
    Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have eCall:=Eval.call eArgs (show lookup code 3=some eraseBody from rfl) eraseRun
  have shorter : erased.domains.length≤s.domains.length := by
    change (Exec.eraseC v c s.domains).1.length≤_
    rw [(eraseC_spec s.domains v c).1]
    exact List.length_filter_le _ _
  obtain ⟨tc,closed,cCost⟩:=complete_closure_RAM19 erased bound (shorter.trans hl) ht
  obtain ⟨tu,lifted,uCost⟩:=eval_transport20 gain_other_children_preserves_closure20 closed
  have cArgs : Evals code env1 [.var 1,.var 3,.var 0] [.nat n,pairsVal erased.tables,stateVal erased.domains] 11 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have cCall:=Eval.call cArgs (show lookup code 9008=some completeCloseBody19 from rfl) lifted
  have returned : Eval code env2 (.pair (.var 0) (.var 4)) (flatValue20 (shortChildC19 s v c).1) 7 := by
    change Eval code env2 (.pair (.var 0) (.var 4))
      (.pair (stateVal (closeC19 erased).1.domains) (pairsVal (closeC19 erased).1.tables)) 7
    rw [close_tables19]
    exact Eval.pair (Eval.var rfl) (Eval.var rfl)
  have paid:=uCost.trans (Nat.mul_le_mul_left (code.length+1) cCost)
  rw [←Nat.mul_assoc] at paid
  refine ⟨(15+te+code.length+1)+((11+tu+code.length+1)+7+1)+1,
    Eval.letE eCall (Eval.letE cCall returned),?_⟩
  unfold gainShortChildFee20
  dsimp only [code] at *
  omega

def gainTwoChildFee20 {n : Nat} (s : Flat19 n) : Nat :=
  2*(assignedFactor gainOtherChildrenProgram20 (n+3)*(s.domains.length+1))+
    (gainOtherChildrenProgram20.length+1)*1000000000000*(n+3)^8+3*gainOtherChildrenProgram20.length+100

theorem gain_two_child_execution20 {n : Nat} (s : Flat19 n) (u v : Fin n) (a b : Color)
    (hl : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun gainOtherChildrenProgram20 [.nat n,stateVal s.domains,pairsVal s.tables,.nat u.val,.nat v.val,.nat a.val,.nat b.val]
      gainTwoChildBody20 (flatValue20 (twoChildC19 s u v a b).1) (gainTwoChildFee20 s) := by
  let code:=gainOtherChildrenProgram20
  let first:=(pinC19 s u a).1
  let second:=(pinC19 first v b).1
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat u.val,.nat v.val,.nat a.val,.nat b.val]
  let env1:=stateVal first.domains::env0
  let env2:=stateVal second.domains::env1
  let env3:=stateVal (closeC19 second).1.domains::env2
  obtain ⟨ta,assignedA,aCost⟩:=assigned_source_execution code rfl s.domains u a
  rw [←gain_pin_domains_assigned20] at assignedA
  have aArgs : Evals code env0 [.pair (.var 3) (.var 5),.var 1] [pairVal (indexPair (u,a)),stateVal s.domains] 16 :=
    Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have aCall:=Eval.call aArgs (show lookup code 16=some assignedBody from rfl) assignedA
  obtain ⟨tb,assignedB,bCost⟩:=assigned_source_execution code rfl first.domains v b
  rw [←gain_pin_domains_assigned20] at assignedB
  have bArgs : Evals code env1 [.pair (.var 5) (.var 7),.var 0] [pairVal (indexPair (v,b)),stateVal first.domains] 19 :=
    Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have bCall:=Eval.call bArgs (show lookup code 16=some assignedBody from rfl) assignedB
  have firstShape:=pin_shape_cost19 s u a
  have secondShape:=pin_shape_cost19 first v b
  have secondBound : second.domains.length≤3*n:=secondShape.1.trans (firstShape.1.trans hl)
  obtain ⟨tc,closed,cCost⟩:=complete_closure_RAM19 second bound secondBound ht
  obtain ⟨tu,lifted,uCost⟩:=eval_transport20 gain_other_children_preserves_closure20 closed
  have cArgs : Evals code env2 [.var 2,.var 4,.var 0] [.nat n,pairsVal second.tables,stateVal second.domains] 13 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have cCall:=Eval.call cArgs (show lookup code 9008=some completeCloseBody19 from rfl) lifted
  have returned : Eval code env3 (.pair (.var 0) (.var 5)) (flatValue20 (twoChildC19 s u v a b).1) 8 := by
    change Eval code env3 (.pair (.var 0) (.var 5))
      (.pair (stateVal (closeC19 second).1.domains) (pairsVal (closeC19 second).1.tables)) 8
    rw [close_tables19]
    exact Eval.pair (Eval.var rfl) (Eval.var rfl)
  have paidB:=bCost.trans (Nat.mul_le_mul_left (assignedFactor code (n+3)) (Nat.add_le_add_right firstShape.1 1))
  have paidC:=uCost.trans (Nat.mul_le_mul_left (code.length+1) cCost)
  rw [←Nat.mul_assoc] at paidC
  refine ⟨(16+ta+code.length+1)+((19+tb+code.length+1)+((13+tu+code.length+1)+8+1)+1)+1,
    Eval.letE aCall (Eval.letE bCall (Eval.letE cCall returned)),?_⟩
  unfold gainTwoChildFee20
  dsimp only [code] at *
  omega

theorem gain_short_child_polynomial20 {n : Nat} (s : Flat19 n) (hl : s.domains.length≤3*n) :
    gainShortChildFee20 s≤10^25*(n+10)^12 := by
  have len : gainOtherChildrenProgram20.length=116:=rfl
  have expanded : gainShortChildFee20 s≤eraseFactor gainOtherChildrenProgram20 (n+3)*(3*n+1)+
      117*1000000000000*(n+3)^8+2*116+100 := by
    unfold gainShortChildFee20
    rw [len]
    gcongr
  apply expanded.trans
  unfold eraseFactor memFactor eqBudget
  rw [len]
  ring_nf
  omega

theorem gain_two_child_polynomial20 {n : Nat} (s : Flat19 n) (hl : s.domains.length≤3*n) :
    gainTwoChildFee20 s≤10^25*(n+10)^12 := by
  have len : gainOtherChildrenProgram20.length=116:=rfl
  have expanded : gainTwoChildFee20 s≤2*(assignedFactor gainOtherChildrenProgram20 (n+3)*(3*n+1))+
      117*1000000000000*(n+3)^8+3*116+100 := by
    unfold gainTwoChildFee20
    rw [len]
    gcongr
  apply expanded.trans
  unfold assignedFactor eqBudget
  rw [len]
  ring_nf
  omega

theorem gain_short_child_shape20 {n : Nat} (s : Flat19 n) (v : Fin n) (c : Color) :
    (shortChildC19 s v c).1.domains.Sublist s.domains ∧ (shortChildC19 s v c).1.tables=s.tables := by
  have erased : (eraseC19 s v c).1.domains.Sublist s.domains := by
    change (Exec.eraseC v c s.domains).1.Sublist s.domains
    rw [(eraseC_spec s.domains v c).1]
    exact List.filter_sublist
  exact ⟨(close_domains_sublist20 (eraseC19 s v c).1).trans erased,close_tables19 _⟩

theorem gain_two_child_shape20 {n : Nat} (s : Flat19 n) (u v : Fin n) (a b : Color) :
    (twoChildC19 s u v a b).1.domains.Sublist s.domains ∧ (twoChildC19 s u v a b).1.tables=s.tables := by
  have first : (pinC19 s u a).1.domains.Sublist s.domains := by
    rw [gain_pin_domains_assigned20]
    exact List.filter_sublist
  have second : (pinC19 (pinC19 s u a).1 v b).1.domains.Sublist (pinC19 s u a).1.domains := by
    rw [gain_pin_domains_assigned20]
    exact List.filter_sublist
  exact ⟨((close_domains_sublist20 (pinC19 (pinC19 s u a).1 v b).1).trans second).trans first,close_tables19 _⟩

end SmallDiameterColoring.D3C65.Gain.Physical20
