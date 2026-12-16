import SmallDiameterColoring.C65OrdinaryControlFees20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Catalog20
open Solver18 Reconstruction20 SamplingRAM20 Ordinary19
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

structure RecursionCode20 (P : Program) (nodeBody : Expr) : Prop where
  leaf : PreservesLookup20 Ordinary20.leafOutputProgram20 P
  frame : PreservesLookup20 reconstructionProgram20 P
  h9853 : lookup P 9853=some liftBody20
  h9504 : lookup P 9504=some applyFrameBody20
  h9505 : lookup P 9505=some nodeBody
  h9506 : lookup P 9506=some solveBody20
  h9507 : lookup P 9507=some scanBody20
  h9508 : lookup P 9508=some applyReturnedBody20
  h9870 : lookup P 9870=some Ordinary20.leafOutputBody20

/-- Recursion and ordered scan are reified here. The node hypothesis is an Eval
proof for one fixed finite body9505, instantiated by the concrete dispatcher. -/
theorem solve_native_execution20 (P : Program) (nodeBody : Expr) (code:RecursionCode20 P nodeBody)
    (nodeTariff:Problem18→Nat)
    (nodeRun:∀p,Canonical19 p→BoundedRun P [edgesVal p.graph,stateVal p.state,.nat p.vertices]
      nodeBody (nativeExpansionVal20 p) (nodeTariff p)) :
    ∀fuel p,Admissible18 p→Canonical19 p→
      BoundedRun P [edgesVal p.graph,stateVal p.state,.nat p.vertices,.nat fuel] solveBody20
        (answerVal20 (solveNative20 fuel p)) (solvePrice20 P nodeTariff fuel p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hp hc
    let env:=[edgesVal p.graph,stateVal p.state,Value.nat p.vertices,Value.nat 0]
    have tested:BoundedRun P env (.bin .eq (.var 3) (.lit 0)) (.nat 1) (5+scalarCost .eq 0 0) := by
      refine ⟨_,?_,le_rfl⟩
      simpa only [evalOp,ite_true,Nat.size_zero,Nat.reduceAdd] using
        Eval.bin .eq (Eval.var (p:=P) (env:=env) (i:=3) rfl) (Eval.lit (p:=P) env 0)
    have args:Evals P env [.var 0,.var 1,.var 2] [edgesVal p.graph,stateVal p.state,.nat p.vertices] 10 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
    have called:=call_run20 args code.h9870 (control_leaf_execution20 P code.leaf p hc)
    have run:=true_run20 (no:=Expr.letE (.call 12 [.var 1,.var 2])
      (.ite (.var 0) .nil (.letE (.call 9505 [.var 1,.var 2,.var 3])
        (.ite (.isnil (.var 0)) (.call 9870 [.var 2,.var 3,.var 4])
          (.letE (.bin .sub (.var 5) (.lit 1)) (.call 9507 [.fst (.var 1),.var 0])))))) tested called
    refine weaken_run20 (by simpa only [solveBody20,solveNative20,env] using run) ?_
    exact solve_zero_price20 (leafFee20 P p) P.length (scalarCost .eq 0 0) (scalarCost .sub 0 1)
  | succ k ih =>
    intro p hp hc
    let env0:=[edgesVal p.graph,stateVal p.state,Value.nat p.vertices,Value.nat (k+1)]
    let env1:=Value.nat 0::env0
    let env2:=nativeExpansionVal20 p::env1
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
    have rejected:(SamplingCost19.reject19 p.state).1=false :=by
      rw [SamplingCost19.reject_value19];exact hp.2.2
    have rejectRun:BoundedRun P [stateVal p.state,.nat p.vertices] rejectBody (.nat 0) (rejectFee20 P p) :=by
      simpa only [rejected,boolVal,Bool.false_eq_true,ite_false,rejectFee20] using
        reject_eval20 P h0 h10 h11 h100 h101 p.state hc.1
    have ra:Evals P env0 [.var 1,.var 2] [stateVal p.state,.nat p.vertices] 8 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have calledReject:=call_run20 ra h12 rejectRun
    have rejectFalse:BoundedRun P env1 (.var 0) (.nat 0) 1 :=⟨_,Eval.var rfl,le_rfl⟩
    have na:Evals P env1 [.var 1,.var 2,.var 3] [edgesVal p.graph,stateVal p.state,.nat p.vertices] 13 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
    have expanded:=call_run20 na code.h9505 (nodeRun p hc)
    cases factory:nativeExpansion20 p with
    | none =>
      have isNil:BoundedRun P env2 (.isnil (.var 0)) (.nat 1) 2 :=
        ⟨_,Eval.isnil_nil (by simpa only [env2,nativeExpansionVal20,factory] using Eval.var (p:=P) (env:=env2) (i:=0) rfl),le_rfl⟩
      have la:Evals P env2 [.var 2,.var 3,.var 4] [edgesVal p.graph,stateVal p.state,.nat p.vertices] 16 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
      have leafCalled:=call_run20 la code.h9870 (control_leaf_execution20 P code.leaf p hc)
      have finished:=true_run20 (no:=.letE (.bin .sub (.var 5) (.lit 1)) (.call 9507 [.fst (.var 1),.var 0])) isNil leafCalled
      have run:=false_run20 (yes:=.call 9870 [.var 0,.var 1,.var 2]) tested
        (let_run20 calledReject (false_run20 (yes:=.nil) rejectFalse (let_run20 expanded finished)))
      have source:solveNative20 (k+1) p=Sampling.leafSolve p.graph p.state :=by
        rw [solveNative20,hp.2.2];simp only [Bool.false_eq_true,ite_false,factory]
      have price:solvePrice20 P nodeTariff (k+1) p=
          rejectFee20 P p+nodeTariff p+solveOverhead20 P (k+1)+leafFee20 P p :=by rw [solvePrice20,factory]
      rw [source,price]
      refine weaken_run20 (by simpa only [solveBody20,env0,env1,env2] using run) ?_
      exact solve_none_price20 (rejectFee20 P p) (nodeTariff p) (leafFee20 P p) P.length
        (scalarCost .eq (k+1) 0) (scalarCost .sub (k+1) 1)
    | some bs =>
      let env3:=Value.nat k::env2
      have isNotNil:BoundedRun P env2 (.isnil (.var 0)) (.nat 0) 2 :=
        ⟨_,Eval.isnil_pair (by simpa only [env2,nativeExpansionVal20,factory] using Eval.var (p:=P) (env:=env2) (i:=0) rfl),le_rfl⟩
      have pred:BoundedRun P env2 (.bin .sub (.var 5) (.lit 1)) (.nat k) (8+scalarCost .sub (k+1) 1) :=by
        refine ⟨_,?_,le_rfl⟩
        simpa only [evalOp,Nat.add_sub_cancel,Nat.size_one,Nat.reduceAdd] using
          Eval.bin .sub (Eval.var (p:=P) (env:=env2) (i:=5) rfl) (Eval.lit (p:=P) env2 1)
      have scanRun:=scan_execution20 P code.frame code.h9853 code.h9504 code.h9506 code.h9507 code.h9508 p k
        (fun b=>solvePrice20 P nodeTariff k b.toBranch.child) bs (by
          intro b hb
          have certified:=native_expansion_children20 p hp hc bs factory b hb
          exact ih b.toBranch.child certified.1 certified.2)
      have sa:Evals P env3 [.fst (.var 1),.var 0] [listVal (bs.map NativeBranch20.value),.nat k] 7 :=by
        exact Evals.cons (Eval.fst (by simpa only [env3,env2,nativeExpansionVal20,factory] using Eval.var (p:=P) (env:=env3) (i:=1) rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
      have calledScan:=call_run20 sa code.h9507 scanRun
      have finished:=false_run20 (yes:=.call 9870 [.var 2,.var 3,.var 4]) isNotNil (let_run20 pred calledScan)
      have run:=false_run20 (yes:=.call 9870 [.var 0,.var 1,.var 2]) tested
        (let_run20 calledReject (false_run20 (yes:=.nil) rejectFalse (let_run20 expanded finished)))
      have source:solveNative20 (k+1) p=
          bs.findSome? (fun b=>(solveNative20 k b.toBranch.child).map b.toBranch.lift) :=by
        rw [solveNative20,hp.2.2];simp only [Bool.false_eq_true,ite_false,factory]
      have price:solvePrice20 P nodeTariff (k+1) p=
          rejectFee20 P p+nodeTariff p+solveOverhead20 P (k+1)+
            scanPrice20 P p.vertices (fun b=>solvePrice20 P nodeTariff k b.toBranch.child) bs :=by rw [solvePrice20,factory]
      rw [source,price]
      refine weaken_run20 (by simpa only [solveBody20,env0,env1,env2,env3] using run) ?_
      exact solve_some_price20 (rejectFee20 P p) (nodeTariff p)
        (scanPrice20 P p.vertices (fun b=>solvePrice20 P nodeTariff k b.toBranch.child) bs) P.length
        (scalarCost .eq (k+1) 0) (scalarCost .sub (k+1) 1)

/-- Functional source equivalence is composed only after operational execution. -/
theorem solve_source_execution20 (P : Program) (nodeBody : Expr) (code:RecursionCode20 P nodeBody)
    (nodeTariff:Problem18→Nat)
    (nodeRun:∀p,Canonical19 p→BoundedRun P [edgesVal p.graph,stateVal p.state,.nat p.vertices]
      nodeBody (nativeExpansionVal20 p) (nodeTariff p))
    (fuel : Nat) (p : Problem18) (hp:Admissible18 p) (hc:Canonical19 p) :
    BoundedRun P [edgesVal p.graph,stateVal p.state,.nat p.vertices,.nat fuel] solveBody20
      (answerVal20 (solveFuel18 fuel p)) (solvePrice20 P nodeTariff fuel p) := by
  rw [←solve_native_source20]
  exact solve_native_execution20 P nodeBody code nodeTariff nodeRun fuel p hp hc

end SmallDiameterColoring.D3C65.OrdinaryControl20
