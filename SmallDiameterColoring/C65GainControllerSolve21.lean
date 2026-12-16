import SmallDiameterColoring.C65GainControllerFees21
import SmallDiameterColoring.C65OrdinaryControlFees20

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Catalog20
open Solver18 Reconstruction20 SamplingRAM20 Ordinary19
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

structure GainRecursionCode21 (P : Program) (nodeBody : Expr) : Prop where
  leaf : PreservesLookup20 gainLeafProgram21 P
  frame : PreservesLookup20 gainFrameProgram21 P
  h13004 : lookup P 13004=some applyGainFrameBody21
  h13100 : lookup P 13100=some nodeBody
  h13106 : lookup P 13106=some gainSolveBody21
  h13107 : lookup P 13107=some gainScanBody21
  h13108 : lookup P 13108=some gainReturnedBody21
  h13008 : lookup P 13008=some gainLeafBody21

def GainExpansionRep21 (p : Problem18) (out : Option (List Value)) : Prop :=
  match nativeExpansion21 p,out with
  | none,none => True
  | some bs,some vs => NativeCanonicalBranchesRep21 bs vs
  | _,_ => False

/-- Operational recursion on actual physical child witnesses; the only node
callback is one fixed body, supplied by the concrete Gain dispatcher. -/
theorem gain_solve_native_execution21 (P : Program) (nodeBody : Expr) (code:GainRecursionCode21 P nodeBody)
    (nodeTariff:Problem18→Nat)
    (nodeRun:∀p,∀s:Physical19.Flat19 p.vertices,Physical19.decode19 s=p.data → CanonicalFlat21 s →
      ∃out,BoundedRun P [.nat p.vertices,stateVal s.domains,pairsVal s.tables]
        nodeBody (optionEnc20 listVal out) (nodeTariff p) ∧ GainExpansionRep21 p out) :
    ∀fuel p,∀s:Physical19.Flat19 p.vertices,Physical19.decode19 s=p.data → CanonicalFlat21 s →
      BoundedRun P [.nat p.vertices,stateVal s.domains,pairsVal s.tables,.nat fuel] gainSolveBody21
        (answerVal21 (solveNative21 fuel p)) (gainSolvePrice21 P nodeTariff fuel p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p s source hc
    let env:=[Value.nat p.vertices,stateVal s.domains,pairsVal s.tables,Value.nat 0]
    have tested:BoundedRun P env (.bin .eq (.var 3) (.lit 0)) (.nat 1) (5+scalarCost .eq 0 0) := by
      refine ⟨_,?_,le_rfl⟩
      simpa only [evalOp,ite_true,Nat.size_zero,Nat.reduceAdd] using
        Eval.bin .eq (Eval.var (p:=P) (env:=env) (i:=3) rfl) (Eval.lit (p:=P) env 0)
    have args:Evals P env [.var 0,.var 1,.var 2] [.nat p.vertices,stateVal s.domains,pairsVal s.tables] 10 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
    have called:=call_run20 args code.h13008 (gain_control_leaf_execution21 P code.leaf p s source hc)
    have run:=true_run20 (no:=Expr.letE (.call 12 [.var 1,.var 0])
      (.ite (.var 0) .nil (.letE (.call 13100 [.var 1,.var 2,.var 3])
        (.ite (.isnil (.var 0)) (.call 13008 [.var 2,.var 3,.var 4])
          (.letE (.bin .sub (.var 5) (.lit 1)) (.call 13107 [.fst (.var 1),.var 0])))))) tested called
    refine weaken_run20 (by simpa only [gainSolveBody21,solveNative21,env] using run) ?_
    exact OrdinaryControl20.solve_zero_price20 (gainLeafBudget21 P p) P.length (scalarCost .eq 0 0) (scalarCost .sub 0 1)
  | succ k ih =>
    intro p s source hc
    let env0:=[Value.nat p.vertices,stateVal s.domains,pairsVal s.tables,Value.nat (k+1)]
    have tested:BoundedRun P env0 (.bin .eq (.var 3) (.lit 0)) (.nat 0) (5+scalarCost .eq (k+1) 0) := by
      refine ⟨_,?_,le_rfl⟩
      simpa only [evalOp,Nat.succ_ne_zero,ite_false,Nat.size_zero,Nat.reduceAdd] using
        Eval.bin .eq (Eval.var (p:=P) (env:=env0) (i:=3) rfl) (Eval.lit (p:=P) env0 0)
    have h0:=code.leaf 0 memPairBody (by rfl)
    have h10:=code.leaf 10 emptyAtBody (by rfl)
    have h11:=code.leaf 11 emptyScanBody (by rfl)
    have h12:=code.leaf 12 rejectBody (by rfl)
    have h100:=code.leaf 100 appendBody (by rfl)
    have h101:=code.leaf 101 rangeBody (by rfl)
    have rejectRun:=gain_control_reject_execution21 P h0 h10 h11 h100 h101 p s source hc
    have ra:Evals P env0 [.var 1,.var 0] [stateVal s.domains,.nat p.vertices] 6 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have calledReject:=call_run20 ra h12 rejectRun
    cases rejectValue:rejected p.data with
    | true =>
      have r:=calledReject
      rw [rejectValue] at r
      let env1:=Value.nat 1::env0
      have yes:BoundedRun P env1 (.var 0) (.nat 1) 1:=⟨1,Eval.var rfl,le_rfl⟩
      have no:BoundedRun P env1 .nil .nil 1:=⟨1,Eval.nil _,le_rfl⟩
      have run:=false_run20 (yes:=.call 13008 [.var 0,.var 1,.var 2]) tested
        (let_run20 r (true_run20 (no:=.letE (.call 13100 [.var 1,.var 2,.var 3])
          (.ite (.isnil (.var 0)) (.call 13008 [.var 2,.var 3,.var 4])
            (.letE (.bin .sub (.var 5) (.lit 1)) (.call 13107 [.fst (.var 1),.var 0])))) yes no))
      refine weaken_run20 (by simpa only [gainSolveBody21,solveNative21,rejectValue,boolVal,ite_true,
        Nat.size_one,env0,env1] using run) ?_
      simp only [gainSolvePrice21,rejectValue,ite_true,gainSolveOverhead21]
      omega
    | false =>
      rw [rejectValue] at calledReject
      let env1:=Value.nat 0::env0
      have rejectFalse:BoundedRun P env1 (.var 0) (.nat 0) 1:=⟨1,Eval.var rfl,le_rfl⟩
      obtain ⟨out,nodeRun',representation⟩:=nodeRun p s source hc
      let env2:=optionEnc20 listVal out::env1
      have na:Evals P env1 [.var 1,.var 2,.var 3] [.nat p.vertices,stateVal s.domains,pairsVal s.tables] 13 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
      have expanded:=call_run20 na code.h13100 nodeRun'
      cases factory:nativeExpansion21 p with
      | none =>
        have outNone:out=none:=by
          cases out <;> simp_all only [GainExpansionRep21,factory]
        subst out
        have isNil:BoundedRun P env2 (.isnil (.var 0)) (.nat 1) 2 :=
          ⟨_,Eval.isnil_nil (by simpa only [env2,optionEnc20] using Eval.var (p:=P) (env:=env2) (i:=0) rfl),le_rfl⟩
        have la:Evals P env2 [.var 2,.var 3,.var 4] [.nat p.vertices,stateVal s.domains,pairsVal s.tables] 16 :=
          Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
        have leafCalled:=call_run20 la code.h13008 (gain_control_leaf_execution21 P code.leaf p s source hc)
        have finished:=true_run20 (no:=.letE (.bin .sub (.var 5) (.lit 1)) (.call 13107 [.fst (.var 1),.var 0])) isNil leafCalled
        have run:=false_run20 (yes:=.call 13008 [.var 0,.var 1,.var 2]) tested
          (let_run20 calledReject (false_run20 (yes:=.nil) rejectFalse (let_run20 expanded finished)))
        have source:solveNative21 (k+1) p=leaf18 p.data :=by
          rw [solveNative21,rejectValue];simp only [Bool.false_eq_true,ite_false,factory]
        have price:gainSolvePrice21 P nodeTariff (k+1) p=
            rejectionTime15 P p.vertices+nodeTariff p+gainSolveOverhead21 P (k+1)+gainLeafBudget21 P p :=by simp only [gainSolvePrice21,rejectValue,Bool.false_eq_true,ite_false,factory];omega
        rw [source,price]
        refine weaken_run20 (by simpa only [gainSolveBody21,env0,env1,env2] using run) ?_
        have arith:=OrdinaryControl20.solve_none_price20 (rejectionTime15 P p.vertices) (nodeTariff p) (gainLeafBudget21 P p) P.length
          (scalarCost .eq (k+1) 0) (scalarCost .sub (k+1) 1)
        unfold gainSolveOverhead21
        omega
      | some bs =>
        obtain ⟨vs,outSome,represented⟩ : ∃vs,out=some vs ∧ NativeCanonicalBranchesRep21 bs vs := by
          cases out with
          | none => simp only [GainExpansionRep21,factory] at representation
          | some vs => exact ⟨vs,rfl,by simpa only [GainExpansionRep21,factory] using representation⟩
        subst out
        let env3:=Value.nat k::env2
        have isNotNil:BoundedRun P env2 (.isnil (.var 0)) (.nat 0) 2 :=
          ⟨_,Eval.isnil_pair (by simpa only [env2,optionEnc20] using Eval.var (p:=P) (env:=env2) (i:=0) rfl),le_rfl⟩
        have pred:BoundedRun P env2 (.bin .sub (.var 5) (.lit 1)) (.nat k) (8+scalarCost .sub (k+1) 1) :=by
          refine ⟨_,?_,le_rfl⟩
          simpa only [evalOp,Nat.add_sub_cancel,Nat.size_one,Nat.reduceAdd] using
            Eval.bin .sub (Eval.var (p:=P) (env:=env2) (i:=5) rfl) (Eval.lit (p:=P) env2 1)
        have scanRun:=gain_scan_execution21 P code.frame code.h13004 code.h13106 code.h13107 code.h13108 p k
          (fun b=>gainSolvePrice21 P nodeTariff k b.toBranch.child) bs vs represented (by
            intro b hb child childSource childCap
            cases b <;> exact ih _ child childSource childCap)
        have sa:Evals P env3 [.fst (.var 1),.var 0] [listVal vs,.nat k] 7 :=by
          exact Evals.cons (Eval.fst (by simpa only [env3,env2,optionEnc20] using Eval.var (p:=P) (env:=env3) (i:=1) rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
        have calledScan:=call_run20 sa code.h13107 scanRun
        have finished:=false_run20 (yes:=.call 13008 [.var 2,.var 3,.var 4]) isNotNil (let_run20 pred calledScan)
        have run:=false_run20 (yes:=.call 13008 [.var 0,.var 1,.var 2]) tested
          (let_run20 calledReject (false_run20 (yes:=.nil) rejectFalse (let_run20 expanded finished)))
        have source:solveNative21 (k+1) p=
            bs.findSome? (fun b=>(solveNative21 k b.toBranch.child).map b.toBranch.lift) :=by
          rw [solveNative21,rejectValue];simp only [Bool.false_eq_true,ite_false,factory]
        have price:gainSolvePrice21 P nodeTariff (k+1) p=
            rejectionTime15 P p.vertices+nodeTariff p+gainSolveOverhead21 P (k+1)+
              gainScanPrice21 P p.vertices (fun b=>gainSolvePrice21 P nodeTariff k b.toBranch.child) bs :=by simp only [gainSolvePrice21,rejectValue,Bool.false_eq_true,ite_false,factory];omega
        rw [source,price]
        refine weaken_run20 (by simpa only [gainSolveBody21,env0,env1,env2,env3] using run) ?_
        have arith:=OrdinaryControl20.solve_some_price20 (rejectionTime15 P p.vertices) (nodeTariff p)
          (gainScanPrice21 P p.vertices (fun b=>gainSolvePrice21 P nodeTariff k b.toBranch.child) bs) P.length
          (scalarCost .eq (k+1) 0) (scalarCost .sub (k+1) 1)
        unfold gainSolveOverhead21
        omega
  

end SmallDiameterColoring.D3C65.Gain.Control21
