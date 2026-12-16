import SmallDiameterColoring.C65OrdinaryControlPack20
import SmallDiameterColoring.C65SamplingWholePolynomial20
import SmallDiameterColoring.C65SamplingForestExits20
import SmallDiameterColoring.C65OrdinaryParameterCatalog20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Parameters
open Solver18 Parameters18 SamplingCost19 SamplingRAM20 Ordinary20 Controller18
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def macroBranches20 (p : Problem18) : Option (List (NativeBranch20 p)) :=
  (ordinaryForest18 p.graph p.state).map (fun trees => (trees.flatMap PhaseTree18.exits).map (.same p))

def macroAfterForestBody20 : Expr := .ite (.isnil (.var 0)) .nil
  (.letE (.call 9861 [.fst (.var 0),.nil])
    (.letE (.call 9501 [.var 0,.pair (.var 5) (.var 7)]) (.pair (.var 0) .nil)))

def macroBody20 : Expr := .letE (.call 15 [.var 1,.var 2])
  (.letE (.call 9335 [.var 0])
    (.letE (.call 9340 [.var 1])
      (.letE (.call 9497 [.var 3,.var 4,.var 5,.var 1,.var 0]) macroAfterForestBody20)))

def macroBranchesVal20 (p : Problem18) : Value := optionEnc20 (fun bs => listVal (bs.map NativeBranch20.value)) (macroBranches20 p)

structure MacroCode20 (P : Program) : Prop where
  whole : WholeCode20 P
  h104 : lookup P 104=some logBody
  h110 : lookup P 110=some trialsBody
  h111 : lookup P 111=some trialPrimeBody
  h112 : lookup P 112=some findPrimeBody
  h9333 : lookup P 9333=some sqrtLoopBody20
  h9334 : lookup P 9334=some sqrtBody20
  h9335 : lookup P 9335=some primeValueBody19
  h9340 : lookup P 9340=some cutoffExpr20
  h9497 : lookup P 9497=some sampleForestBody20
  h9860 : lookup P 9860=some treeExitsBody20
  h9861 : lookup P 9861=some forestExitsBody20
  h9500 : lookup P 9500=some packStateBody20
  h9501 : lookup P 9501=some packStatesBody20

def macroPostTime20 (P : Program) (p : Problem18) : Option (List (PhaseTree18 p.vertices))→Nat
  | none =>5
  | some trees =>10*loopFactor P (treeExitsFactor20 P)*(forestVisits18 trees+1)^4+
      loopFactor P 15*(4*(trees.flatMap PhaseTree18.exits).length+1)+2*P.length+50

theorem macro_post_execution20 (P : Program) (code : MacroCode20 P) (p : Problem18) (prime j : Nat)
    (forest : Option (List (PhaseTree18 p.vertices))) :
    BoundedRun P [optionEnc20 (fun trees => listVal (trees.map treeVal20)) forest,
      .nat j,.nat prime,.nat p.measure,edgesVal p.graph,stateVal p.state,.nat p.vertices]
      macroAfterForestBody20
      (optionEnc20 (fun bs => listVal (bs.map NativeBranch20.value))
        (forest.map (fun trees => (trees.flatMap PhaseTree18.exits).map (NativeBranch20.same p))))
      (macroPostTime20 P p forest) := by
  cases forest with
  | none =>
    have test : Eval P [.nil,.nat j,.nat prime,.nat p.measure,edgesVal p.graph,stateVal p.state,.nat p.vertices]
        (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    exact ⟨5,by simpa only [macroAfterForestBody20,optionEnc20,Option.map_none,Nat.size_one] using
      (Eval.ite_pos (no:=.letE (.call 9861 [.fst (.var 0),.nil])
        (.letE (.call 9501 [.var 0,.pair (.var 5) (.var 7)]) (.pair (.var 0) .nil)))
        (by decide : (1:Nat)≠0) test (Eval.nil _)),le_rfl⟩
  | some trees =>
    let states:=trees.flatMap PhaseTree18.exits
    let env0:=[Value.pair (listVal (trees.map treeVal20)) .nil,.nat j,.nat prime,.nat p.measure,
      edgesVal p.graph,stateVal p.state,.nat p.vertices]
    let env1:=statesVal15 states::env0
    let env2:=sameBranchesVal20 p states::env1
    obtain ⟨te,ee,be⟩:=forest_exits_eval20 P code.whole.choose.family.paths.h100 code.h9860 code.h9861 trees
    obtain ⟨tp,ep,bp⟩:=pack_states_execution20 P code.h9500 code.h9501 p states
    have ae : Evals P env0 [.fst (.var 0),.nil] [listVal (trees.map treeVal20),.nil] 6 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.nil _) (Evals.nil _))
    have ap : Evals P env1 [.var 0,.pair (.var 5) (.var 7)] [statesVal15 states,sameFrameCtx20 p] 19 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.nil _))
    have result : Eval P env2 (.pair (.var 0) .nil) (.pair (sameBranchesVal20 p states) .nil) 3 :=
      Eval.pair (Eval.var rfl) (Eval.nil _)
    have test : Eval P env0 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have run:=Eval.ite_zero (yes:=.nil) test
      (Eval.letE (Eval.call ae code.h9861 ee) (Eval.letE (Eval.call ap code.h9501 ep) result))
    refine ⟨2+((6+te+P.length+1)+((19+tp+P.length+1)+3+1)+1)+1,?_,?_⟩
    · simpa only [macroAfterForestBody20,env0,env1,env2,optionEnc20,Option.map,sameBranchesVal20,
        List.map_map,Function.comp_def,states] using run
    · dsimp only [macroPostTime20]
      dsimp only [states] at bp
      omega

theorem macro_forest_source20 (p : Problem18) (large : largeCheck18 p.measure=true) :
    (sampleForestC19 p.graph p.state
      (show 0<primeValue18 p.measure from lt_trans (quantitative18 _ large).positive (quantitative18 _ large).primeLower)
      (cutoff18 p.measure)).1=ordinaryForest18 p.graph p.state := by
  rw [sample_forest_value19]
  unfold ordinaryForest18
  have h : largeCheck18 (mu p.state)=true := large
  rw [dif_pos h]
  rfl

def macroTime20 (P : Program) (p : Problem18) (large : largeCheck18 p.measure=true) : Nat :=
  muTime P p.vertices+(strictPrimeBudget19 P p.measure+6)+cutoffTime20 P p.measure+
    wholeFactor20 P p.vertices p.state.length p.graph.edges.length (primeValue18 p.measure) (cutoff18 p.measure)*
      (sampleForestC20 p.graph p.state
        (show 0<primeValue18 p.measure from lt_trans (quantitative18 _ large).positive (quantitative18 _ large).primeLower)
        (cutoff18 p.measure)).2+
    macroPostTime20 P p (ordinaryForest18 p.graph p.state)+4*P.length+100

theorem macro_execution20 (P : Program) (code : MacroCode20 P) (p : Problem18)
    (canonical : Ordinary19.Canonical19 p) (large : largeCheck18 p.measure=true) :
    BoundedRun P [edgesVal p.graph,stateVal p.state,.nat p.vertices] macroBody20
      (macroBranchesVal20 p) (macroTime20 P p large) := by
  have pp : 0<primeValue18 p.measure := lt_trans (quantitative18 _ large).positive (quantitative18 _ large).primeLower
  let forest:=(sampleForestC19 p.graph p.state pp (cutoff18 p.measure)).1
  let env0:=[edgesVal p.graph,stateVal p.state,Value.nat p.vertices]
  let env1:=Value.nat p.measure::env0
  let env2:=Value.nat (primeValue18 p.measure)::env1
  let env3:=Value.nat (cutoff18 p.measure)::env2
  obtain ⟨tm,em,bm⟩:=mu_source_execution P code.whole.grow.select.sampling.h0 code.whole.grow.h14
    code.whole.grow.select.sampling.h100 code.whole.grow.select.sampling.h101 p.state canonical.1
  rw [(muC_spec p.state).1] at em
  obtain ⟨tp,ep,bp⟩:=prime_value_generic_execution20 P code.whole.grow.select.sampling.h100
    code.whole.grow.select.sampling.h101 code.h110 code.h111 code.h112 p.measure
  obtain ⟨tj,ej,bj⟩:=cutoff_execution20 P code.h104 code.h9333 code.h9334
    code.whole.grow.select.sampling.h100 code.whole.grow.select.sampling.h101 code.h110 code.h111 code.h112 code.h9335 p.measure
  obtain ⟨tf,ef,bf⟩:=whole_eval20 P code.whole p.graph p.state canonical.1 canonical.2 pp (cutoff18 p.measure)
  obtain ⟨tx,ex,bx⟩:=macro_post_execution20 P code p (primeValue18 p.measure) (cutoff18 p.measure) forest
  have am : Evals P env0 [.var 1,.var 2] [stateVal p.state,.nat p.vertices] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have ap : Evals P env1 [.var 0] [.nat p.measure] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have aj : Evals P env2 [.var 1] [.nat p.measure] 4 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have af : Evals P env3 [.var 3,.var 4,.var 5,.var 1,.var 0]
      [edgesVal p.graph,stateVal p.state,.nat p.vertices,.nat (primeValue18 p.measure),.nat (cutoff18 p.measure)] 24 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
  have run:=Eval.letE (Eval.call am code.whole.grow.h15 em) (Eval.letE (Eval.call ap code.h9335 ep)
    (Eval.letE (Eval.call aj code.h9340 ej) (Eval.letE (Eval.call af code.h9497 ef) ex)))
  have source : forest=ordinaryForest18 p.graph p.state := macro_forest_source20 p large
  refine ⟨(8+tm+P.length+1)+((3+tp+P.length+1)+((4+tj+P.length+1)+((24+tf+P.length+1)+tx+1)+1)+1)+1,?_,?_⟩
  · simpa only [macroBody20,macroBranchesVal20,macroBranches20,env0,env1,env2,env3,forest,source] using run
  · change tx≤macroPostTime20 P p forest at bx
    rw [source] at bx
    unfold macroTime20
    omega

end SmallDiameterColoring.D3C65.OrdinaryControl20
