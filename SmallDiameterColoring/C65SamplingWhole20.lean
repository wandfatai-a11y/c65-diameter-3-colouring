import SmallDiameterColoring.C65SamplingForest20
import SmallDiameterColoring.C65SamplingWholeSource20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19 Catalog20
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

structure WholeCode20 (P : Program) : Prop where
  choose : ChooseCode20 P
  grow : GrowCode20 P
  d2 : PreservesLookup20 D2Program15.d2Program15 P
  h251 : lookup P 251=some coloringsBody
  h256 : lookup P 256=some pinChildBody
  h9405 : lookup P 9405=some sampleBody20
  h9445 : lookup P 9445=some seedFamilyBody20
  h9448 : lookup P 9448=some chooseSeedBody20
  h9494 : lookup P 9494=some phaseBody20
  h9495 : lookup P 9495=some forestMapBody20
  h9496 : lookup P 9496=some forestBody20

def wholeFactor20 (P : Program) (n L e p j : Nat) : Nat :=
  chooseSeedFactor20 P n L e p j+seedFamilyFactor20 P n L e p j+
    sampleFactor20 P n p j+muTime P n+forestFactor20 P n+2*P.length+300

theorem whole_none_price20 (F A C a : Nat) (ha:A≤F) (hc:C+200≤F) :
  (21+A*a+C+1)+(2+1+2)+1≤F*(a+1) := by nlinarith

theorem whole_some_price20 (F A B D M H C a b d m f h : Nat)
    (ha:A≤F) (hb:B≤F) (hd:D≤F) (hm:M≤F) (hh:H≤F) (hc:C+200≤F) :
    (21+A*a+C+1)+(2+(2+(((33+B*b+C+1)+((2+(((39+D*d+C+1)+(((18+M*m+C+1)+((f+((42+H*h+C+1)+3+1)+1))+1))+1))+1))+1))+1)+1)+1≤F*(a+b+d+m+f+h+8) := by
  have aP:=Nat.mul_le_mul_right a ha
  have bP:=Nat.mul_le_mul_right b hb
  have dP:=Nat.mul_le_mul_right d hd
  have mP:=Nat.mul_le_mul_right m hm
  have hP:=Nat.mul_le_mul_right h hh
  have fP:=Nat.mul_le_mul_right f (show 1≤F by omega)
  nlinarith

theorem whole_factor_eval20 {n p : Nat} (P : Program) (code:WholeCode20 P) (F : Nat)
    (ha:chooseSeedFactor20 P n L e p j≤F) (hb:seedFamilyFactor20 P n L e p j≤F)
    (hd:sampleFactor20 P n p j≤F) (hm:muTime P n≤F) (hh:forestFactor20 P n≤F) (hc:P.length+200≤F)
    (G : EGraph n) (initial : State n) (hi:initial.length≤3*n) (he:G.edges.length≤n*n)
    (hL:initial.length=L) (hE:G.edges.length=e) (hp:0<p) :
    BoundedRun P [edgesVal G,stateVal initial,.nat n,.nat p,.nat j] sampleForestBody20
      (optionEnc20 (fun trees=>listVal (trees.map treeVal20)) (sampleForestC20 G initial hp j).1)
      (F*(sampleForestC20 G initial hp j).2) := by
  let winner:=chooseSeedC20 G initial hp j
  let env0:=[edgesVal G,stateVal initial,Value.nat n,Value.nat p,Value.nat j]
  let env1:=optionEnc20 seedVal winner.1::env0
  have chooseRun:=choose_seed_eval20 P code.choose G initial hi he hp j
  have aa:Evals P env0 [.var 0,.var 1,.var 2,.var 3,.var 4]
      [edgesVal G,stateVal initial,.nat n,.nat p,.nat j] 21 := (Evals.cons (Eval.var (i:=0) rfl) (Evals.cons (Eval.var (i:=1) rfl) (Evals.cons (Eval.var (i:=2) rfl) (Evals.cons (Eval.var (i:=3) rfl) (Evals.cons (Eval.var (i:=4) rfl) (Evals.nil _))))))
  have chosen:=call_run20 aa code.h9448 chooseRun
  cases choice:winner.1 with
  | none =>
    have test:BoundedRun P env1 (.isnil (.var 0)) (.nat 1) 2 :=
      ⟨_,Eval.isnil_nil (by simpa only [env1,choice,optionEnc20] using Eval.var (p:=P) (env:=env1) (i:=0) rfl),le_rfl⟩
    have no:BoundedRun P env1 .nil .nil 1 :=⟨1,Eval.nil _,le_rfl⟩
    have run:=let_run20 chosen (true_run20 (no:=sampleForestContinue20) test no)
    have source:sampleForestC20 G initial hp j=(none,winner.2+1) := by
      rw [sampleForestC20];dsimp only;rw [show (chooseSeedC20 G initial hp j).1=none from choice]
    simp only [source]
    refine weaken_run20 (by simpa only [sampleForestBody20,sampleForestContinue20,env0,env1,optionEnc20] using run) ?_
    exact whole_none_price20 F (chooseSeedFactor20 P n initial.length G.edges.length p j) P.length winner.2
      (by simpa only [hL,hE] using ha) hc
  | some seed =>
    let family:=seedFamily20 G initial hp j seed
    let seeds:=sampleC19 initial hp seed j
    let m:=measure19 initial
    let fuel:=add19 m.1 1
    let trees:=forestDataC19 G initial family.1.1 seeds.1 fuel.1
    let env2:=seedVal seed::env1
    let env3:=Value.pair (rowsVal20 family.1.1) (.nat family.1.2)::env2
    let env4:=rowsVal20 family.1.1::env3
    let env5:=vertexListVal seeds.1::env4
    let env6:=Value.nat m.1::env5
    let env7:=Value.nat fuel.1::env6
    let env8:=listVal (trees.1.map treeVal20)::env7
    have seedRun:BoundedRun P env1 (.fst (.var 0)) (seedVal seed) 2 :=
      ⟨_,Eval.fst (by simpa only [env1,choice,optionEnc20] using Eval.var (p:=P) (env:=env1) (i:=0) rfl),le_rfl⟩
    have familyRun:=seed_family_eval20 P code.choose.family G initial hi he hp j seed
    have ab:Evals P env2 [.var 2,.var 3,.var 4,.var 5,.var 0,.var 6]
        [edgesVal G,stateVal initial,.nat n,.nat p,seedVal seed,.nat j] 33 := (Evals.cons (Eval.var (i:=2) rfl) (Evals.cons (Eval.var (i:=3) rfl) (Evals.cons (Eval.var (i:=4) rfl) (Evals.cons (Eval.var (i:=5) rfl) (Evals.cons (Eval.var (i:=0) rfl) (Evals.cons (Eval.var (i:=6) rfl) (Evals.nil _)))))))
    have built:=call_run20 ab code.h9445 familyRun
    have rowsRun:BoundedRun P env3 (.fst (.var 0)) (rowsVal20 family.1.1) 2 :=⟨_,Eval.fst (Eval.var rfl),le_rfl⟩
    have sampleRun:=sample_eval20 P code.choose.family.sampling initial hp seed j
    have ad:Evals P env4 [.var 5,.var 6,.var 7,.var 2,.var 8]
        [stateVal initial,.nat n,.nat p,seedVal seed,.nat j] 39 := (Evals.cons (Eval.var (i:=5) rfl) (Evals.cons (Eval.var (i:=6) rfl) (Evals.cons (Eval.var (i:=7) rfl) (Evals.cons (Eval.var (i:=2) rfl) (Evals.cons (Eval.var (i:=8) rfl) (Evals.nil _))))))
    have sampled:=call_run20 ad code.h9405 sampleRun
    have measureRun:=measure_eval20 P code.grow.select.sampling.h0 code.grow.h14
      code.grow.select.sampling.h100 code.grow.select.sampling.h101 initial hi
    have am:Evals P env5 [.var 6,.var 7] [stateVal initial,.nat n] 18 := (Evals.cons (Eval.var (i:=6) rfl) (Evals.cons (Eval.var (i:=7) rfl) (Evals.nil _)))
    have measured:=call_run20 am code.grow.h15 measureRun
    have fuelRun:BoundedRun P env6 (.bin .add (.var 0) (.lit 1)) (.nat fuel.1) fuel.2 := by
      refine ⟨fuel.2,?_,le_rfl⟩
      simpa only [fuel,add19,natOp19,Nat.size_one,Nat.reduceAdd] using
        Eval.bin .add (Eval.var (p:=P) (env:=env6) (i:=0) rfl) (Eval.lit (p:=P) env6 1)
    have fuelCap:fuel.1≤n+1 := by
      rw [add_value19,measure_value19]
      exact Nat.add_le_add_right (D2.mu_le_vertices initial) 1
    have forestRun:=forest_eval20 P code.grow code.d2 code.h251 code.h256 code.h9494 code.h9495
      G initial hi he family.1.1 seeds.1 fuel.1 fuelCap
    have ah:Evals P env7 [.var 7,.var 8,.var 3,.var 2,.var 9,.var 0]
        [edgesVal G,stateVal initial,rowsVal20 family.1.1,vertexListVal seeds.1,.nat n,.nat fuel.1] 42 := (Evals.cons (Eval.var (i:=7) rfl) (Evals.cons (Eval.var (i:=8) rfl) (Evals.cons (Eval.var (i:=3) rfl) (Evals.cons (Eval.var (i:=2) rfl) (Evals.cons (Eval.var (i:=9) rfl) (Evals.cons (Eval.var (i:=0) rfl) (Evals.nil _)))))))
    have grown:=call_run20 ah code.h9496 forestRun
    have pack:BoundedRun P env8 (.pair (.var 0) .nil) (.pair (listVal (trees.1.map treeVal20)) .nil) 3 :=
      ⟨_,Eval.pair (Eval.var rfl) (Eval.nil _),le_rfl⟩
    have branch:=let_run20 seedRun (let_run20 built (let_run20 rowsRun (let_run20 sampled
      (let_run20 measured (let_run20 fuelRun (let_run20 grown pack))))))
    have test:BoundedRun P env1 (.isnil (.var 0)) (.nat 0) 2 :=
      ⟨_,Eval.isnil_pair (by simpa only [env1,choice,optionEnc20] using Eval.var (p:=P) (env:=env1) (i:=0) rfl),le_rfl⟩
    have run:=let_run20 chosen (false_run20 (yes:=.nil) test branch)
    have source:sampleForestC20 G initial hp j=
        (some trees.1,winner.2+family.2+seeds.2+m.2+fuel.2+trees.2+8) := by
      rw [sampleForestC20];dsimp only;rw [show (chooseSeedC20 G initial hp j).1=some seed from choice]
    simp only [source]
    refine weaken_run20 (by simpa only [sampleForestBody20,sampleForestContinue20,env0,env1,env2,env3,env4,env5,env6,env7,env8,
      optionEnc20,winner,family,seeds,m,fuel,trees] using run) ?_
    exact whole_some_price20 F (chooseSeedFactor20 P n initial.length G.edges.length p j)
      (seedFamilyFactor20 P n initial.length G.edges.length p j) (sampleFactor20 P n p j)
      (muTime P n) (forestFactor20 P n) P.length winner.2 family.2 seeds.2 m.2 fuel.2 trees.2
      (by simpa only [hL,hE] using ha) (by simpa only [hL,hE] using hb) hd hm hh hc

theorem whole_eval20 {n p : Nat} (P : Program) (code:WholeCode20 P)
    (G : EGraph n) (initial : State n) (hi:initial.length≤3*n) (he:G.edges.length≤n*n) (hp:0<p) (j : Nat) :
    BoundedRun P [edgesVal G,stateVal initial,.nat n,.nat p,.nat j] sampleForestBody20
      (optionEnc20 (fun trees=>listVal (trees.map treeVal20)) (sampleForestC19 G initial hp j).1)
      (wholeFactor20 P n initial.length G.edges.length p j*(sampleForestC20 G initial hp j).2) := by
  rw [←sample_forest_source_value20]
  exact whole_factor_eval20 P code (wholeFactor20 P n initial.length G.edges.length p j)
    (by unfold wholeFactor20;omega) (by unfold wholeFactor20;omega) (by unfold wholeFactor20;omega)
    (by unfold wholeFactor20;omega) (by unfold wholeFactor20;omega) (by unfold wholeFactor20;omega)
    G initial hi he rfl rfl hp

end SmallDiameterColoring.D3C65.SamplingRAM20
