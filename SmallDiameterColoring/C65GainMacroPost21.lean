import SmallDiameterColoring.C65GainSamplingExits21
import SmallDiameterColoring.C65GainBranchRepresentation21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open SamplingRAM20 SamplingRAM21 Physical19 Physical20 Controller18
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

def domainBranchValue21 {n : Nat} (initial : Flat19 n) (domains : State n) : Value :=
  .pair (listVal [.nat n,stateVal domains,pairsVal initial.tables]) (listVal [.nat 0])

def packDomainContext21 {n : Nat} (initial : Flat19 n) : Value := .pair (.nat n) (pairsVal initial.tables)

def packDomainBranchBody21 : Expr := .pair
  (exprList [.fst (.var 1),.var 0,.snd (.var 1)]) (exprList [.lit 0])
def packDomainBranchesBody21 : Expr := mapLoopBody 13111 13110
def macroPostBody21 : Expr := .ite (.isnil (.var 0)) .nil
  (.letE (.call 9861 [.fst (.var 0),.nil])
    (.letE (.call 13111 [.var 0,.pair (.var 2) (.var 3)]) (.pair (.var 0) .nil)))

def packDomainEntries21 : Program := [(13110,packDomainBranchBody21),(13111,packDomainBranchesBody21)]
def macroPostEntries21 : Program := [(13112,macroPostBody21)]
def macroPostProgram21 : Program := sampleForestGainProgram21++exitsEntries20++packDomainEntries21++macroPostEntries21

theorem pack_domain_branch_execution21 {n : Nat} (P : Program) (initial : Flat19 n) (domains : State n) :
    Eval P [stateVal domains,packDomainContext21 initial] packDomainBranchBody21
      (domainBranchValue21 initial domains) 15 := by
  simpa only [packDomainBranchBody21,domainBranchValue21,packDomainContext21,exprList,listVal,
      List.foldr_cons,List.foldr_nil,Nat.size_zero] using
    Eval.pair (Eval.pair (Eval.fst (Eval.var (p:=P) (env:=[stateVal domains,packDomainContext21 initial]) (i:=1) rfl))
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.snd (Eval.var rfl)) (Eval.nil _))))
      (Eval.pair (Eval.lit _ 0) (Eval.nil _))

def packDomainBranchesFee21 (P : Program) (k : Nat) : Nat := loopFactor P 15*(4*k+1)

theorem pack_domain_branches_execution21 {n : Nat} (P : Program)
    (h13110:lookup P 13110=some packDomainBranchBody21)
    (h13111:lookup P 13111=some packDomainBranchesBody21)
    (initial : Flat19 n) (states : List (State n)) :
    BoundedRun P [statesVal15 states,packDomainContext21 initial] packDomainBranchesBody21
      (listVal (states.map (domainBranchValue21 initial))) (packDomainBranchesFee21 P states.length) := by
  let f:=fun ds:State n => (ds,1)
  obtain ⟨t,ev,paid⟩:=map_loop_execution P 13111 13110 packDomainBranchBody21 h13111 h13110
    stateVal (domainBranchValue21 initial) f states (packDomainContext21 initial) 15
      (fun ds _=>⟨15,pack_domain_branch_execution21 P initial ds,le_rfl⟩)
  have count:=Costed.mapM_bound f states 1 (by intros;exact Nat.le_refl 1)
  refine ⟨t,?_,?_⟩
  · simpa only [packDomainBranchesBody21,statesVal15,Costed.mapM_value,f,List.map_map,Function.comp_def] using ev
  · exact paid.trans (Nat.mul_le_mul_left _ (by omega:(Costed.mapM f states).2≤4*states.length+1))

def macroTreeValues21 {n : Nat} (initial : Flat19 n) (trees : List (PhaseTree18 n)) : List Value :=
  (trees.flatMap PhaseTree18.exits).map (domainBranchValue21 initial)

def macroPostFee21 (P : Program) {n : Nat} : Option (List (PhaseTree18 n)) → Nat
  | none => 5
  | some trees => 10*loopFactor P (treeExitsFactor20 P)*(forestVisits18 trees+1)^4+
      packDomainBranchesFee21 P (trees.flatMap PhaseTree18.exits).length+2*P.length+100

theorem macro_post_execution21 {n : Nat} (P : Program)
    (h100:lookup P 100=some SIM14.Arithmetic.appendBody)
    (h9860:lookup P 9860=some treeExitsBody20) (h9861:lookup P 9861=some forestExitsBody20)
    (h13110:lookup P 13110=some packDomainBranchBody21)
    (h13111:lookup P 13111=some packDomainBranchesBody21)
    (initial : Flat19 n) (forest : Option (List (PhaseTree18 n))) :
    BoundedRun P [optionEnc20 (fun trees=>listVal (trees.map treeVal20)) forest,.nat n,pairsVal initial.tables]
      macroPostBody21 (optionEnc20 (fun trees=>listVal (macroTreeValues21 initial trees)) forest) (macroPostFee21 P forest) := by
  cases forest with
  | none =>
    let env:=[Value.nil,.nat n,pairsVal initial.tables]
    have test:Eval P env (.isnil (.var 0)) (.nat 1) 2:=Eval.isnil_nil (Eval.var rfl)
    refine ⟨5,?_,Nat.le_refl 5⟩
    simpa only [macroPostBody21,optionEnc20,Nat.size_one] using
      (Eval.ite_pos (no:=.letE (.call 9861 [.fst (.var 0),.nil])
        (.letE (.call 13111 [.var 0,.pair (.var 2) (.var 3)]) (.pair (.var 0) .nil)))
        (by decide:(1:Nat)≠0) test (Eval.nil env))
  | some trees =>
    let states:=trees.flatMap PhaseTree18.exits
    let env0:=[Value.pair (listVal (trees.map treeVal20)) .nil,.nat n,pairsVal initial.tables]
    let env1:=statesVal15 states::env0
    let env2:=listVal (macroTreeValues21 initial trees)::env1
    obtain ⟨te,ee,be⟩:=forest_exits_eval20 P h100 h9860 h9861 trees
    obtain ⟨tp,ep,bp⟩:=pack_domain_branches_execution21 P h13110 h13111 initial states
    have ea:Evals P env0 [.fst (.var 0),.nil] [listVal (trees.map treeVal20),.nil] 6 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.nil _) (Evals.nil _))
    have pa:Evals P env1 [.var 0,.pair (.var 2) (.var 3)] [statesVal15 states,packDomainContext21 initial] 12 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.nil _))
    have result:Eval P env2 (.pair (.var 0) .nil) (.pair (listVal (macroTreeValues21 initial trees)) .nil) 3 :=
      Eval.pair (Eval.var rfl) (Eval.nil _)
    have test:Eval P env0 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have run:=Eval.ite_zero (yes:=.nil) test
      (Eval.letE (Eval.call ea h9861 ee) (Eval.letE (Eval.call pa h13111 ep) result))
    refine ⟨2+((6+te+P.length+1)+((12+tp+P.length+1)+3+1)+1)+1,?_,?_⟩
    · simpa only [macroPostBody21,optionEnc20,env0,env1,env2,states,macroTreeValues21] using run
    · change tp≤packDomainBranchesFee21 P (trees.flatMap PhaseTree18.exits).length at bp
      change _≤10*loopFactor P (treeExitsFactor20 P)*(forestVisits18 trees+1)^4+
        packDomainBranchesFee21 P (trees.flatMap PhaseTree18.exits).length+2*P.length+100
      omega

theorem macro_post_closed_execution21 {n : Nat} (initial : Flat19 n) (forest : Option (List (PhaseTree18 n))) :
    BoundedRun macroPostProgram21
      [optionEnc20 (fun trees=>listVal (trees.map treeVal20)) forest,.nat n,pairsVal initial.tables]
      macroPostBody21 (optionEnc20 (fun trees=>listVal (macroTreeValues21 initial trees)) forest)
      (macroPostFee21 macroPostProgram21 forest) :=
  macro_post_execution21 macroPostProgram21 rfl rfl rfl rfl rfl initial forest

theorem domain_branch_rep21 {n : Nat} (initial : Flat19 n) (domains : State n) :
    NativeBranchRep21 (.same ⟨n,decode19 initial⟩ (decode19 (phaseFlat21 initial domains)))
      (domainBranchValue21 initial domains) :=
  ⟨phaseFlat21 initial domains,rfl,rfl⟩

end SmallDiameterColoring.D3C65.Gain.Control21
