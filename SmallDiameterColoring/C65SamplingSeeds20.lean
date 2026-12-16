import SmallDiameterColoring.C65SamplingFamily20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def nonzeroSeed20 {p : Nat} (seed : Sampling.Seed p) : Costed.Run Bool :=
  let q:=eq19 seed.1.val 0
  (!q.1,q.2+2)

def nonzeroSeedBody20 : Expr := .ite (.bin .eq (.fst (.var 0)) (.lit 0)) (.lit 0) (.lit 1)

theorem nonzero_seed_eval20 {p : Nat} (P : Program) (seed : Sampling.Seed p) (ctx : Value) :
    BoundedRun P [seedVal seed,ctx] nonzeroSeedBody20 (boolVal (nonzeroSeed20 seed).1) (nonzeroSeed20 seed).2 := by
  let env:=[seedVal seed,ctx]
  have eq:Eval P env (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat (evalOp .eq seed.1.val 0))
      (3+scalarCost .eq seed.1.val 0) := by
    simpa only [Nat.size_zero,Nat.reduceAdd] using Eval.bin .eq (Eval.fst (Eval.var (p:=P) (env:=env) (i:=0) rfl)) (Eval.lit _ 0)
  by_cases h:seed.1.val=0
  · rw [show evalOp .eq seed.1.val 0=1 by simp [evalOp,h]] at eq
    refine ⟨6+scalarCost .eq seed.1.val 0,?_,?_⟩
    · have run:=Eval.ite_pos (no:=.lit 1) (by decide:(1:Nat)≠0) eq (Eval.lit _ 0)
      convert run using 1 <;> simp [nonzeroSeedBody20,nonzeroSeed20,eq19,h,boolVal,env,Nat.size_one] <;> omega
    · simp [nonzeroSeed20,eq19];omega
  · rw [show evalOp .eq seed.1.val 0=0 by simp [evalOp,h]] at eq
    refine ⟨6+scalarCost .eq seed.1.val 0,?_,?_⟩
    · have run:=Eval.ite_zero (yes:=.lit 0) eq (Eval.lit _ 1)
      convert run using 1 <;> simp [nonzeroSeedBody20,nonzeroSeed20,eq19,h,boolVal,env,Nat.size_one] <;> omega
    · simp [nonzeroSeed20,eq19];omega

def poolScan20 : Expr := filterLoopBody 9441 9440
def poolBody20 : Expr := .letE (.call 285 [.var 0]) (.call 9441 [.var 0,.nil])

def seedPool20 (p : Nat) : Costed.Run (List (Sampling.Seed p)) :=
  let seeds:=Sampling.seedsC p
  let kept:=Costed.filterM nonzeroSeed20 seeds.1
  (kept.1,seeds.2+kept.2+1)

theorem seed_pool_value20 (p : Nat) : (seedPool20 p).1=(bijectiveSeeds19 p).1 := by
  rw [seeds_value19]
  simp only [seedPool20,Costed.filterM_value,Sampling.seedsC_value,nonzeroSeed20,eq19,bijectiveSeeds]
  apply List.filter_congr
  intro seed hs
  simp

def seedPoolFactor20 (P : Program) (p : Nat) : Nat := seedsFactor P p+loopFactor P 1+2*P.length+20

theorem seed_pool_eval20 (P : Program)
    (h100:lookup P 100=some Arithmetic.appendBody) (h101:lookup P 101=some Arithmetic.rangeBody)
    (h281:lookup P 281=some pairBody) (h282:lookup P 282=some productRowBody)
    (h283:lookup P 283=some productRowAdapterBody) (h284:lookup P 284=some productBody)
    (h285:lookup P 285=some seedsBody) (h9440:lookup P 9440=some nonzeroSeedBody20)
    (h9441:lookup P 9441=some poolScan20) (p : Nat) :
    BoundedRun P [.nat p] poolBody20 (listVal ((seedPool20 p).1.map seedVal))
      (seedPoolFactor20 P p*(seedPool20 p).2) := by
  let seeds:=Sampling.seedsC p
  let kept:=Costed.filterM nonzeroSeed20 seeds.1
  obtain ⟨ts,hs,hS⟩:=seeds_body_execution P h100 h101 h281 h282 h283 h284 p
  have aS:Evals P [.nat p] [.var 0] [.nat p] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have allSeeds:=Eval.call aS h285 hs
  obtain ⟨tf,hf,hF⟩:=filter_loop_execution P 9441 9440 nonzeroSeedBody20 h9441 h9440 seedVal
    nonzeroSeed20 seeds.1 .nil 1 (by intro seed hseed;simpa only [Nat.one_mul] using nonzero_seed_eval20 P seed .nil)
  have aF:Evals P [listVal (seeds.1.map seedVal),.nat p] [.var 0,.nil] [listVal (seeds.1.map seedVal),.nil] 5 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.nil _) (Evals.nil _))
  have filtered:=Eval.call aF h9441 hf
  refine ⟨3+ts+P.length+1+(5+tf+P.length+1)+1,?_,?_⟩
  · simpa only [poolBody20,seedPool20,seeds,kept] using Eval.letE allSeeds filtered
  · unfold seedPoolFactor20 seedPool20
    dsimp only [seeds,kept] at *
    nlinarith

def seedEntries20 : Program := [(9440,nonzeroSeedBody20),(9441,poolScan20),(9442,poolBody20)]
def seedProgram20 : Program := familyProgram20++seedEntries20

theorem seed_pool_closed_eval20 (p : Nat) :
    BoundedRun seedProgram20 [.nat p] poolBody20 (listVal ((seedPool20 p).1.map seedVal))
      (seedPoolFactor20 seedProgram20 p*(seedPool20 p).2) :=
  seed_pool_eval20 seedProgram20 rfl rfl rfl rfl rfl rfl rfl rfl rfl p

end SmallDiameterColoring.D3C65.SamplingRAM20
