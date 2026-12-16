import SmallDiameterColoring.C65OrdinaryControlCatalog20
import SmallDiameterColoring.C65OrdinaryControlAuxCosts20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Catalog20
open Solver18 Ordinary19 SamplingRAM20 Reconstruction20
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def articleControlBody20 : Expr :=.letE (.call 5 [.var 0,.var 1,.var 2])
  (.letE (.call 12 [.var 0,.var 3])
    (.ite (.var 0) .nil
      (.letE (.call 15 [.var 1,.var 4])
        (.letE (.bin .add (.var 0) (.lit 1)) (.call 9506 [.var 4,.var 3,.var 6,.var 0])))))

def articleControlEntries20 : Program :=[(9509,articleControlBody20)]
def articleControlProgram20 : Program :=ordinaryControlProgram20++articleControlEntries20

def propagationFee20 (P : Program) (n : Nat) : Nat :=100000000*(P.length+1)*(n+5)^10

def initialProblem20 {n : Nat} (G : EGraph n) (s : State n) : Problem18 :=⟨n,G,saturate G s⟩

def articlePrice20 {n : Nat} (G : EGraph n) (s : State n) : Nat :=
  let p:=initialProblem20 G s
  propagationFee20 articleControlProgram20 n+rejectFee20 articleControlProgram20 p+
    4*articleControlProgram20.length+200+
    (if reject p.state then 0 else muTime articleControlProgram20 n+scalarCost .add p.measure 1+
      (articleControlProgram20.length+1)*
        solvePrice20 ordinaryControlProgram20 (nodeTariff20 ordinaryControlProgram20) (p.measure+1) p)

theorem initial_measure_source20 {n : Nat} (G : EGraph n) (s : State n) :
    (initialProblem20 G s).measure=articleMeasure18 G s :=rfl

theorem article_propagation_execution20 {n : Nat} (G : EGraph n) (s : State n)
    (hs:s.length≤3*n) (he:G.edges.length≤n*n) :
    BoundedRun articleControlProgram20 [edgesVal G,stateVal s,.nat n] saturateBody
      (stateVal (saturate G s)) (propagationFee20 articleControlProgram20 n) :=by
  let P:=articleControlProgram20
  obtain ⟨t,run,paid⟩:=saturate_source_execution P rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl G s
  rw [saturateC_result] at run
  have count:=propagate_count19 G s (Nat.le_refl n) hs he
  have factor:=saturateFactor_polynomial P n
  have total:=paid.trans (Nat.mul_le_mul factor count)
  refine ⟨t,run,total.trans (le_of_eq ?_)⟩
  unfold propagationFee20
  ring

theorem article_reject_price20 (S R C : Nat) :
    (10+S+C+1)+((8+R+C+1)+(1+1+2)+1)+1≤S+R+4*C+200 :=by omega

theorem article_accept_price20 (S R M U C add : Nat) :
    (10+S+C+1)+((8+R+C+1)+(1+((10+M+C+1)+((3+add)+(22+U+C+1)+1)+1)+1)+1)+1≤
      S+R+4*C+200+(M+add+U) :=by omega

/-- The article interface pays initial propagation and rejection before computing
mu0. The recursive solver receives exactly mu0+1 and returns a physical color list. -/
theorem article_control_closed_execution20 {n : Nat} (G : EGraph n) (s : State n)
    (hs:s.length≤3*n) (he:G.edges.length≤n*n)
    (diameter:D3.DiameterAtMostThree (simpleOf G)) :
    BoundedRun articleControlProgram20 [edgesVal G,stateVal s,.nat n] articleControlBody20
      (answerVal20 (articleSolve18 G s)) (articlePrice20 G s) :=by
  let P:=articleControlProgram20
  let p:=initialProblem20 G s
  let env0:=[edgesVal G,stateVal s,Value.nat n]
  let env1:=stateVal p.state::env0
  let env2:=boolVal (reject p.state)::env1
  have cap:p.state.length≤3*n:=(saturate_spec G s).2.2.1.trans hs
  have sa:Evals P env0 [.var 0,.var 1,.var 2] [edgesVal G,stateVal s,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have closed:=call_run20 sa (show lookup P 5=some saturateBody from rfl) (article_propagation_execution20 G s hs he)
  have rejectRun:=reject_eval20 P (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) p.state cap
  rw [SamplingCost19.reject_value19] at rejectRun
  have ra:Evals P env1 [.var 0,.var 3] [stateVal p.state,.nat n] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have rejected:=call_run20 ra (show lookup P 12=some rejectBody from rfl) rejectRun
  by_cases hr:reject p.state=true
  · have condition:BoundedRun P env2 (.var 0) (.nat 1) 1 :=
      ⟨_,by simpa only [env2,hr,boolVal,ite_true] using Eval.var (p:=P) (env:=env2) (i:=0) rfl,le_rfl⟩
    have no:BoundedRun P env2 .nil .nil 1 :=⟨_,Eval.nil _,le_rfl⟩
    have finished:=true_run20 (no:=.letE (.call 15 [.var 1,.var 4])
      (.letE (.bin .add (.var 0) (.lit 1)) (.call 9506 [.var 4,.var 3,.var 6,.var 0]))) condition no
    have run:=let_run20 closed (let_run20 rejected finished)
    have source:articleSolve18 G s=none :=by
      change solveFuel18 (p.measure+1) p=none
      rw [solveFuel18,hr];simp only [ite_true]
    rw [source]
    refine weaken_run20 (by simpa only [articleControlBody20,answerVal20,env0,env1,env2,p,initialProblem20,P] using run) ?_
    have price:articlePrice20 G s=propagationFee20 P n+rejectFee20 P p+4*P.length+200 :=by
      simp only [articlePrice20,hr,ite_true,Nat.add_zero,p,P]
    rw [price]
    exact article_reject_price20 (propagationFee20 P n) (rejectFee20 P p) P.length
  have hr0:reject p.state=false:=Bool.eq_false_iff.mpr hr
  have condition:BoundedRun P env2 (.var 0) (.nat 0) 1 :=
    ⟨_,by simpa only [env2,hr0,boolVal,Bool.false_eq_true,ite_false] using Eval.var (p:=P) (env:=env2) (i:=0) rfl,le_rfl⟩
  have admissible:Admissible18 p:=⟨diameter,(saturate_spec G s).1,hr0⟩
  have canonical:Canonical19 p:=⟨cap,he⟩
  obtain ⟨tm,em,bm⟩:=mu_source_execution P (by rfl) (by rfl) (by rfl) (by rfl) p.state cap
  rw [(muC_spec p.state).1] at em
  have measured:BoundedRun P [stateVal p.state,.nat n] muBody (.nat p.measure) (muTime P n):=⟨tm,em,bm⟩
  have ma:Evals P env2 [.var 1,.var 4] [stateVal p.state,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have calledMeasure:=call_run20 ma (show lookup P 15=some muBody from rfl) measured
  let env3:=Value.nat p.measure::env2
  let env4:=Value.nat (p.measure+1)::env3
  have added:BoundedRun P env3 (.bin .add (.var 0) (.lit 1)) (.nat (p.measure+1)) (3+scalarCost .add p.measure 1):=by
    refine ⟨_,?_,le_rfl⟩
    simpa only [evalOp,Nat.size_one,Nat.reduceAdd] using
      Eval.bin .add (Eval.var (p:=P) (env:=env3) (i:=0) rfl) (Eval.lit (p:=P) env3 1)
  obtain ⟨t,old,paid⟩:=solve_fuel_closed_execution20 (p.measure+1) p admissible canonical
  obtain ⟨u,translated,hu⟩:=eval_append20 articleControlEntries20 old
  have solved:BoundedRun P [edgesVal G,stateVal p.state,.nat n,.nat (p.measure+1)] solveBody20
      (answerVal20 (solveFuel18 (p.measure+1) p))
      ((P.length+1)*solvePrice20 ordinaryControlProgram20 (nodeTariff20 ordinaryControlProgram20) (p.measure+1) p):=
    ⟨u,translated,hu.trans (Nat.mul_le_mul_left _ paid)⟩
  have args:Evals P env4 [.var 4,.var 3,.var 6,.var 0]
      [edgesVal G,stateVal p.state,.nat n,.nat (p.measure+1)] 22 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil _))))
  have calledSolve:=call_run20 args (show lookup P 9506=some solveBody20 from rfl) solved
  have finished:=false_run20 (yes:=.nil) condition (let_run20 calledMeasure (let_run20 added calledSolve))
  have run:=let_run20 closed (let_run20 rejected finished)
  refine weaken_run20 (by simpa only [articleControlBody20,articleSolve18,env0,env1,env2,env3,env4,p,initialProblem20,P] using run) ?_
  have price:articlePrice20 G s=propagationFee20 P n+rejectFee20 P p+4*P.length+200+
      (muTime P n+scalarCost .add p.measure 1+(P.length+1)*
        solvePrice20 ordinaryControlProgram20 (nodeTariff20 ordinaryControlProgram20) (p.measure+1) p) :=by
    simp only [articlePrice20,hr0,Bool.false_eq_true,ite_false,p,P]
  rw [price]
  exact article_accept_price20 (propagationFee20 P n) (rejectFee20 P p) (muTime P n)
    ((P.length+1)*solvePrice20 ordinaryControlProgram20 (nodeTariff20 ordinaryControlProgram20) (p.measure+1) p)
    P.length (scalarCost .add p.measure 1)

end SmallDiameterColoring.D3C65.OrdinaryControl20
