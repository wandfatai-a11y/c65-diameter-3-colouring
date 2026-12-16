import SmallDiameterColoring.C65SamplingSeedFamily20
import SmallDiameterColoring.C65SamplingSeeds20
import SmallDiameterColoring.C65SamplingArgmax20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def seedCtx20 {n : Nat} (G : EGraph n) (s : State n) (p j : Nat) : Value :=
  listVal [edgesVal G,stateVal s,.nat n,.nat p,.nat j]

def seedScore20 {n p : Nat} (G : EGraph n) (s : State n) (hp:0<p) (j : Nat) (seed:Sampling.Seed p) : Costed.Run Nat :=
  let family:=seedFamily20 G s hp j seed
  (family.1.2,family.2+1)

def seedScoreBody20 : Expr := .snd (.call 9445
  [listField 1 0,listField 1 1,listField 1 2,listField 1 3,.var 0,listField 1 4])
def seedScoreFactor20 (P : Program) (n L e p j : Nat) : Nat := seedFamilyFactor20 P n L e p j+P.length+50

theorem seed_score_eval20 {n p : Nat} (P : Program) (code:SeedFamilyCode20 P)
    (h9445:lookup P 9445=some seedFamilyBody20) (G : EGraph n) (s : State n)
    (hs:s.length≤3*n) (he:G.edges.length≤n*n) (hp:0<p) (j : Nat) (seed:Sampling.Seed p) :
    BoundedRun P [seedVal seed,seedCtx20 G s p j] seedScoreBody20 (.nat (seedScore20 G s hp j seed).1)
      (seedScoreFactor20 P n s.length G.edges.length p j*(seedScore20 G s hp j seed).2) := by
  obtain ⟨t,ht,hT⟩:=seed_family_eval20 P code G s hs he hp j seed
  have args:Evals P [seedVal seed,seedCtx20 G s p j]
      [listField 1 0,listField 1 1,listField 1 2,listField 1 3,.var 0,listField 1 4]
      [edgesVal G,stateVal s,.nat n,.nat p,seedVal seed,.nat j] 33 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
        (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))
          (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Evals.nil _))))))
  refine ⟨33+t+P.length+1+1,Eval.snd (Eval.call args h9445 ht),?_⟩
  unfold seedScore20 seedScoreFactor20
  nlinarith

def seedArgmax20 : Expr := argmaxBody20 9447 9446
def chooseSeedBody20 : Expr := .letE (.call 9442 [.var 3])
  (.call 9447 [.nil,.var 0,exprList [.var 1,.var 2,.var 3,.var 4,.var 5]])

def chooseSeedC20 {n p : Nat} (G : EGraph n) (s : State n) (hp:0<p) (j : Nat) :=
  let pool:=seedPool20 p
  let winner:=argmaxScan19 (seedScore20 G s hp j) none pool.1
  (winner.1,pool.2+winner.2+1)

theorem choose_seed_value20 {n p : Nat} (G : EGraph n) (s : State n) (hp:0<p) (j : Nat) :
    (chooseSeedC20 G s hp j).1=(chooseSeed19 G s hp j).1 := by
  simp only [chooseSeedC20,chooseSeed19,argmax_scan_value19,seed_pool_value20]
  simp only [seedScore20]
  change ((bijectiveSeeds19 p).1).argmax (fun seed:Sampling.Seed p=>(seedFamily20 G s hp j seed).1.2)=
    ((bijectiveSeeds19 p).1).argmax (fun seed:Sampling.Seed p=>(familyScore19 G s hp j seed).1)
  have scores : (fun seed:Sampling.Seed p=>(seedFamily20 G s hp j seed).1.2)=
      (fun seed:Sampling.Seed p=>(familyScore19 G s hp j seed).1) := funext (seed_family_score_value20 G s hp j)
  rw [scores]

structure ChooseCode20 (P : Program) : Prop where
  family : SeedFamilyCode20 P
  h281 : lookup P 281=some pairBody
  h282 : lookup P 282=some productRowBody
  h283 : lookup P 283=some productRowAdapterBody
  h284 : lookup P 284=some productBody
  h285 : lookup P 285=some seedsBody
  h9440 : lookup P 9440=some nonzeroSeedBody20
  h9441 : lookup P 9441=some poolScan20
  h9442 : lookup P 9442=some poolBody20
  h9445 : lookup P 9445=some seedFamilyBody20
  h9446 : lookup P 9446=some seedScoreBody20
  h9447 : lookup P 9447=some seedArgmax20

def chooseSeedFactor20 (P : Program) (n L e p j : Nat) : Nat :=
  seedPoolFactor20 P p+argmaxFactor20 P (seedScoreFactor20 P n L e p j)+2*P.length+100

theorem choose_seed_eval20 {n p : Nat} (P : Program) (code:ChooseCode20 P) (G : EGraph n) (s : State n)
    (hs:s.length≤3*n) (he:G.edges.length≤n*n) (hp:0<p) (j : Nat) :
    BoundedRun P [edgesVal G,stateVal s,.nat n,.nat p,.nat j] chooseSeedBody20
      (optionEnc20 seedVal (chooseSeedC20 G s hp j).1)
      (chooseSeedFactor20 P n s.length G.edges.length p j*(chooseSeedC20 G s hp j).2) := by
  let pool:=seedPool20 p
  let winner:=argmaxScan19 (seedScore20 G s hp j) none pool.1
  let env0:=[edgesVal G,stateVal s,Value.nat n,Value.nat p,Value.nat j]
  let env1:=listVal (pool.1.map seedVal)::env0
  obtain ⟨tp,hpRun,hP⟩:=seed_pool_eval20 P code.family.paths.h100 code.family.paths.h101 code.h281 code.h282
    code.h283 code.h284 code.h285 code.h9440 code.h9441 p
  have ap:Evals P env0 [.var 3] [.nat p] 6 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have poolRun:=Eval.call ap code.h9442 hpRun
  obtain ⟨ta,ha,hA⟩:=argmax_eval20 P 9447 9446 seedScoreBody20 code.h9447 code.h9446 seedVal
    (seedScore20 G s hp j) (seedCtx20 G s p j) (seedScoreFactor20 P n s.length G.edges.length p j)
    (fun seed=>seed_score_eval20 P code.family code.h9445 G s hs he hp j seed) none pool.1
  have aa:Evals P env1 [.nil,.var 0,exprList [.var 1,.var 2,.var 3,.var 4,.var 5]]
      [optionEnc20 (seedVal (p:=p)) none,listVal (pool.1.map seedVal),seedCtx20 G s p j] 32 :=
    Evals.cons (Eval.nil _) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
        (Eval.pair (Eval.var rfl) (Eval.nil _)))))) (Evals.nil _)))
  have winnerRun:=Eval.call aa code.h9447 ha
  refine ⟨6+tp+P.length+1+(32+ta+P.length+1)+1,?_,?_⟩
  · simpa only [chooseSeedBody20,chooseSeedC20,pool,winner,env0,env1] using Eval.letE poolRun winnerRun
  · unfold chooseSeedFactor20 chooseSeedC20
    dsimp only [pool,winner] at *
    nlinarith

def chooseEntries20 : Program := [(9446,seedScoreBody20),(9447,seedArgmax20),(9448,chooseSeedBody20)]
def chooseProgram20 : Program := seedFamilyProgram20++seedEntries20++chooseEntries20

theorem choose_family_code20 : SeedFamilyCode20 chooseProgram20 := by
  constructor
  · constructor
    · constructor
      · constructor <;> rfl
      all_goals rfl
    all_goals rfl
  · constructor <;> rfl
  all_goals rfl

theorem choose_code20 : ChooseCode20 chooseProgram20 := by
  constructor
  · exact choose_family_code20
  all_goals rfl

theorem choose_seed_closed_eval20 {n p : Nat} (G : EGraph n) (s : State n)
    (hs:s.length≤3*n) (he:G.edges.length≤n*n) (hp:0<p) (j : Nat) :
    BoundedRun chooseProgram20 [edgesVal G,stateVal s,.nat n,.nat p,.nat j] chooseSeedBody20
      (optionEnc20 seedVal (chooseSeed19 G s hp j).1)
      (chooseSeedFactor20 chooseProgram20 n s.length G.edges.length p j*(chooseSeedC20 G s hp j).2) := by
  simpa only [choose_seed_value20] using choose_seed_eval20 chooseProgram20 choose_code20 G s hs he hp j

end SmallDiameterColoring.D3C65.SamplingRAM20
