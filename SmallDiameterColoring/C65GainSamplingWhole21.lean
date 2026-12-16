import SmallDiameterColoring.C65GainSamplingWholeData21
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Catalog20
open SamplingCost19 SamplingRAM20 Physical19 Physical20 Control21
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem whole_gain_execution21 {n p : Nat} (P : Program) (code : WholeGainCode21 P)
    (G : EGraph n) (initial : Flat19 n) (hi : initial.domains.length≤3*n) (he : G.edges.length≤n*n)
    (ht : initial.tables.length≤9*n*n) (hBound : ∀z∈initial.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (hp : 0<p) (j : Nat) :
    BoundedRun P [edgesVal G,stateVal initial.domains,.nat n,.nat p,.nat j,pairsVal initial.tables]
      sampleForestGainBody21 (optionEnc20 (fun trees=>listVal (trees.map treeVal20)) (sampleForestGain21 G initial hp j))
      (sampleForestGainPrice21 P G initial hp j) := by
  let winner:=chooseSeedC20 G initial.domains hp j
  let env0:=[edgesVal G,stateVal initial.domains,Value.nat n,Value.nat p,Value.nat j,pairsVal initial.tables]
  let env1:=optionEnc20 seedVal winner.1::env0
  have chooseRun:=choose_seed_eval20 P code.choose G initial.domains hi he hp j
  have aa:Evals P env0 [.var 0,.var 1,.var 2,.var 3,.var 4]
      [edgesVal G,stateVal initial.domains,.nat n,.nat p,.nat j] 21 := (Evals.cons (Eval.var (i:=0) rfl) (Evals.cons (Eval.var (i:=1) rfl) (Evals.cons (Eval.var (i:=2) rfl) (Evals.cons (Eval.var (i:=3) rfl) (Evals.cons (Eval.var (i:=4) rfl) (Evals.nil _))))))
  have chosen:=call_run20 aa code.h9448 chooseRun
  cases choice:winner.1 with
  | none =>
    have test:BoundedRun P env1 (.isnil (.var 0)) (.nat 1) 2 :=
      ⟨_,Eval.isnil_nil (by simpa only [env1,choice,optionEnc20] using Eval.var (p:=P) (env:=env1) (i:=0) rfl),le_rfl⟩
    have no:BoundedRun P env1 .nil .nil 1 :=⟨1,Eval.nil _,le_rfl⟩
    have run:=let_run20 chosen (true_run20 (no:=sampleForestGainContinue21) test no)
    have source : sampleForestGain21 G initial hp j=none := by
      unfold sampleForestGain21
      rw [show (chooseSeedC20 G initial.domains hp j).1=none from choice]
    rw [source]
    refine weaken_run20 (by simpa only [sampleForestGainBody21,sampleForestGainContinue21,env0,env1,optionEnc20] using run) ?_
    unfold sampleForestGainPrice21
    dsimp only
    rw [show (chooseSeedC20 G initial.domains hp j).1=none from choice]
    dsimp only
    nlinarith only []
  | some seed =>
    let family:=seedFamily20 G initial.domains hp j seed
    let seeds:=sampleC19 initial.domains hp seed j
    let m:=measure19 initial.domains
    let fuel:=add19 m.1 1
    let trees:=forestGain21 initial family.1.1 seeds.1 fuel.1
    let env2:=seedVal seed::env1
    let env3:=Value.pair (rowsVal20 family.1.1) (.nat family.1.2)::env2
    let env4:=rowsVal20 family.1.1::env3
    let env5:=vertexListVal seeds.1::env4
    let env6:=Value.nat m.1::env5
    let env7:=Value.nat fuel.1::env6
    let env8:=listVal (trees.map treeVal20)::env7
    have seedRun:BoundedRun P env1 (.fst (.var 0)) (seedVal seed) 2 :=
      ⟨_,Eval.fst (by simpa only [env1,choice,optionEnc20] using Eval.var (p:=P) (env:=env1) (i:=0) rfl),le_rfl⟩
    have familyRun:=seed_family_eval20 P code.choose.family G initial.domains hi he hp j seed
    have ab:Evals P env2 [.var 2,.var 3,.var 4,.var 5,.var 0,.var 6]
        [edgesVal G,stateVal initial.domains,.nat n,.nat p,seedVal seed,.nat j] 33 := (Evals.cons (Eval.var (i:=2) rfl) (Evals.cons (Eval.var (i:=3) rfl) (Evals.cons (Eval.var (i:=4) rfl) (Evals.cons (Eval.var (i:=5) rfl) (Evals.cons (Eval.var (i:=0) rfl) (Evals.cons (Eval.var (i:=6) rfl) (Evals.nil _)))))))
    have built:=call_run20 ab code.h9445 familyRun
    have rowsRun:BoundedRun P env3 (.fst (.var 0)) (rowsVal20 family.1.1) 2 :=⟨_,Eval.fst (Eval.var rfl),le_rfl⟩
    have sampleRun:=sample_eval20 P code.choose.family.sampling initial.domains hp seed j
    have ad:Evals P env4 [.var 5,.var 6,.var 7,.var 2,.var 8]
        [stateVal initial.domains,.nat n,.nat p,seedVal seed,.nat j] 39 := (Evals.cons (Eval.var (i:=5) rfl) (Evals.cons (Eval.var (i:=6) rfl) (Evals.cons (Eval.var (i:=7) rfl) (Evals.cons (Eval.var (i:=2) rfl) (Evals.cons (Eval.var (i:=8) rfl) (Evals.nil _))))))
    have sampled:=call_run20 ad code.h9405 sampleRun
    have measureRun:=measure_eval20 P code.choose.family.sampling.h0 code.h14
      code.choose.family.sampling.h100 code.choose.family.sampling.h101 initial.domains hi
    have am:Evals P env5 [.var 6,.var 7] [stateVal initial.domains,.nat n] 18 := (Evals.cons (Eval.var (i:=6) rfl) (Evals.cons (Eval.var (i:=7) rfl) (Evals.nil _)))
    have measured:=call_run20 am code.h15 measureRun
    have fuelRun:BoundedRun P env6 (.bin .add (.var 0) (.lit 1)) (.nat fuel.1) fuel.2 := by
      refine ⟨fuel.2,?_,le_rfl⟩
      simpa only [fuel,add19,natOp19,Nat.size_one,Nat.reduceAdd] using
        Eval.bin .add (Eval.var (p:=P) (env:=env6) (i:=0) rfl) (Eval.lit (p:=P) env6 1)
    have fuelCap:fuel.1≤n+1 := by
      rw [add_value19,measure_value19]
      exact Nat.add_le_add_right (D2.mu_le_vertices initial.domains) 1
    have forestRun:=forest_gain_execution21 P code.forest initial hi ht hBound family.1.1 seeds.1 fuel.1 fuelCap
    have ah : Evals P env7 [.var 9,.var 8,.var 12,.var 3,.var 2,.var 0]
        [.nat n,stateVal initial.domains,pairsVal initial.tables,rowsVal20 family.1.1,vertexListVal seeds.1,.nat fuel.1] 47 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))))
    have grown:=call_run20 ah code.h12004 forestRun
    have pack:BoundedRun P env8 (.pair (.var 0) .nil) (.pair (listVal (trees.map treeVal20)) .nil) 3 :=
      ⟨_,Eval.pair (Eval.var rfl) (Eval.nil _),le_rfl⟩
    have branch:=let_run20 seedRun (let_run20 built (let_run20 rowsRun (let_run20 sampled
      (let_run20 measured (let_run20 fuelRun (let_run20 grown pack))))))
    have test:BoundedRun P env1 (.isnil (.var 0)) (.nat 0) 2 :=
      ⟨_,Eval.isnil_pair (by simpa only [env1,choice,optionEnc20] using Eval.var (p:=P) (env:=env1) (i:=0) rfl),le_rfl⟩
    have run:=let_run20 chosen (false_run20 (yes:=.nil) test branch)
    have fuelValue : fuel.1=mu initial.domains+1 := by rw [add_value19,measure_value19]
    have source : sampleForestGain21 G initial hp j=some trees := by
      unfold sampleForestGain21
      rw [show (chooseSeedC20 G initial.domains hp j).1=some seed from choice]
      change some (forestGain21 initial family.1.1 seeds.1 (mu initial.domains+1))=some trees
      rw [←fuelValue]
    rw [source]
    refine weaken_run20 (by simpa only [sampleForestGainBody21,sampleForestGainContinue21,env0,env1,env2,env3,env4,env5,env6,env7,env8,
      optionEnc20,winner,family,seeds,m,fuel,trees] using run) ?_
    unfold sampleForestGainPrice21
    dsimp only
    rw [show (chooseSeedC20 G initial.domains hp j).1=some seed from choice]
    dsimp only [winner,family,seeds,m,fuel,trees]
    nlinarith only []

theorem whole_gain_closed_execution21 {n p : Nat} (G : EGraph n) (initial : Flat19 n)
    (hi : initial.domains.length≤3*n) (he : G.edges.length≤n*n)
    (ht : initial.tables.length≤9*n*n) (hb : ∀z∈initial.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (hp : 0<p) (j : Nat) :
    BoundedRun sampleForestGainProgram21 [edgesVal G,stateVal initial.domains,.nat n,.nat p,.nat j,pairsVal initial.tables]
      sampleForestGainBody21 (optionEnc20 (fun trees=>listVal (trees.map treeVal20)) (sampleForestGain21 G initial hp j))
      (sampleForestGainPrice21 sampleForestGainProgram21 G initial hp j) :=
  whole_gain_execution21 sampleForestGainProgram21 whole_gain_code21 G initial hi he ht hb hp j

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
