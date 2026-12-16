import SmallDiameterColoring.C65SamplingPreparation20
import SmallDiameterColoring.C65SamplingFamily20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19 GeometryRAM20
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def thresholdBody20 : Expr := .bin .mul (.bin .mul (.bin .mul (.lit 64) (.var 0)) (.var 1)) (.var 2)

theorem threshold_eval20 (P : Program) (m j D : Nat) :
    BoundedRun P [.nat m,.nat j,.nat D] thresholdBody20 (.nat (threshold19 m j D).1)
      (2*(threshold19 m j D).2) := by
  have mul1:=Eval.bin BinOp.mul (Eval.lit (p:=P) [.nat m,.nat j,.nat D] 64) (Eval.var (p:=P) (i:=0) rfl)
  have mul2:=Eval.bin BinOp.mul mul1 (Eval.var (p:=P) (i:=1) rfl)
  have mul3:=Eval.bin BinOp.mul mul2 (Eval.var (p:=P) (i:=2) rfl)
  have size64:(64:Nat).size=7 := by have h:=Nat.size_pow (n:=6);norm_num at h;exact h
  refine ⟨14+scalarCost .mul 64 m+scalarCost .mul (64*m) j+scalarCost .mul (64*m*j) D,?_,?_⟩
  · convert mul3 using 1 <;> simp only [thresholdBody20,threshold19,mul19,natOp19,evalOp,size64] <;> omega
  · simp only [threshold19,mul19,natOp19,evalOp];omega

def measure_eval_factor20 (P : Program) (n : Nat) : Nat := muTime P n

theorem measure_eval20 {n : Nat} (P : Program) (h0:lookup P 0=some memPairBody)
    (h14:lookup P 14=some muScanBody) (h100:lookup P 100=some Arithmetic.appendBody)
    (h101:lookup P 101=some Arithmetic.rangeBody) (s : State n) (hs:s.length≤3*n) :
    BoundedRun P [stateVal s,.nat n] muBody (.nat (measure19 s).1) (muTime P n*(measure19 s).2) := by
  obtain ⟨t,ht,hT⟩:=mu_source_execution P h0 h14 h100 h101 s hs
  have value:(muC s).1=(measure19 s).1 := (muC_spec s).1.trans (measure_value19 s).symm
  rw [value] at ht
  have positive:1≤(measure19 s).2 := by unfold measure19;dsimp only;omega
  exact ⟨t,ht,hT.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (muTime P n) positive)⟩

def seedFamily20 {n p : Nat} (G : EGraph n) (s : State n) (hp:0<p) (j : Nat) (seed:Sampling.Seed p) :=
  let rows:=weightedPaths19 G s
  let sample:=sampleC19 s hp seed j
  let m:=measure19 s
  let D:=factorialC19 n
  let threshold:=threshold19 m.1 j D.1
  let family:=scoredFamily20 G sample.1 rows.1 p threshold.1
  (family.1,rows.2+sample.2+m.2+D.2+threshold.2+family.2+6)

theorem seed_family_rows_value20 {n p : Nat} (G : EGraph n) (s : State n) (hp:0<p) (j : Nat) (seed:Sampling.Seed p) :
    (seedFamily20 G s hp j seed).1.1=(integerFamily19 G s hp j seed).1 := by
  simp only [seedFamily20,measure_value19,factorial_value19,threshold_value19]
  exact scored_family_rows_value20 G s hp j seed

theorem seed_family_score_value20 {n p : Nat} (G : EGraph n) (s : State n) (hp:0<p) (j : Nat) (seed:Sampling.Seed p) :
    (seedFamily20 G s hp j seed).1.2=(familyScore19 G s hp j seed).1 := by
  simp only [seedFamily20,measure_value19,factorial_value19,threshold_value19]
  exact scored_family_score_value20 G s hp j seed

def seedFamilyBody20 : Expr := .letE (.call 9423 [.var 0,.var 1,.var 2])
  (.letE (.call 9405 [.var 2,.var 3,.var 4,.var 5,.var 6])
    (.letE (.call 15 [.var 3,.var 4])
      (.letE (.call 9420 [.var 5])
        (.letE (.call 9437 [.var 1,.var 9,.var 0])
          (.call 9436 [.var 4,.var 5,.var 3,.var 8,.var 0])))))

structure SeedFamilyCode20 (P : Program) : Prop where
  paths : PathsCode20 P
  sampling : SampleCode20 P
  h15 : lookup P 15=some muBody
  h9405 : lookup P 9405=some sampleBody20
  h9410 : lookup P 9410=some sumRowsBody20
  h9411 : lookup P 9411=some endpointTestBody20
  h9412 : lookup P 9412=some endpointScan20
  h9413 : lookup P 9413=some endpointRowsBody20
  h9414 : lookup P 9414=some cutoffRowBody20
  h9415 : lookup P 9415=some trimScan20
  h9416 : lookup P 9416=some trimRowsBody20
  h9420 : lookup P 9420=some factorialBody20
  h9421 : lookup P 9421=some weightRowBody20
  h9422 : lookup P 9422=some weightScan20
  h9423 : lookup P 9423=some weightedPathsBody20
  h9430 : lookup P 9430=some markPointBody20
  h9431 : lookup P 9431=some markScan20
  h9432 : lookup P 9432=some markedSampleBody20
  h9433 : lookup P 9433=some markRowBody20
  h9434 : lookup P 9434=some markRowsScan20
  h9435 : lookup P 9435=some markRowsBody20
  h9436 : lookup P 9436=some scoredFamilyBody20
  h9437 : lookup P 9437=some thresholdBody20
  h9823 : lookup P 9823=some selectedPathsBody20

def seedFamilyFactor20 (P : Program) (n L e p j : Nat) : Nat := preparationFactor20 P n L e+
  sampleFactor20 P n p j+muTime P n+factorialFactor20 P+2+scoredFamilyFactor20 P n+6*P.length+200

theorem seed_family_eval20 {n p : Nat} (P : Program) (code:SeedFamilyCode20 P)
    (G : EGraph n) (s : State n) (hs:s.length≤3*n) (he:G.edges.length≤n*n)
    (hp:0<p) (j : Nat) (seed:Sampling.Seed p) :
    BoundedRun P [edgesVal G,stateVal s,.nat n,.nat p,seedVal seed,.nat j] seedFamilyBody20
      (.pair (rowsVal20 (seedFamily20 G s hp j seed).1.1) (.nat (seedFamily20 G s hp j seed).1.2))
      (seedFamilyFactor20 P n s.length G.edges.length p j*(seedFamily20 G s hp j seed).2) := by
  let rows:=weightedPaths19 G s
  let sample:=sampleC19 s hp seed j
  let m:=measure19 s
  let D:=factorialC19 n
  let threshold:=threshold19 m.1 j D.1
  let family:=scoredFamily20 G sample.1 rows.1 p threshold.1
  let env0:=[edgesVal G,stateVal s,Value.nat n,Value.nat p,seedVal seed,Value.nat j]
  let env1:=rowsVal20 rows.1::env0
  let env2:=vertexListVal sample.1::env1
  let env3:=Value.nat m.1::env2
  let env4:=Value.nat D.1::env3
  let env5:=Value.nat threshold.1::env4
  obtain ⟨tw,hw,hW⟩:=weighted_paths_eval20 P code.paths code.h9823 code.h9420 code.h9421 code.h9422 G s hs he
  have aw:Evals P env0 [.var 0,.var 1,.var 2] [edgesVal G,stateVal s,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have weighted:=Eval.call aw code.h9423 hw
  obtain ⟨ts,es,hS⟩:=sample_eval20 P code.sampling s hp seed j
  have aS:Evals P env1 [.var 2,.var 3,.var 4,.var 5,.var 6]
      [stateVal s,.nat n,.nat p,seedVal seed,.nat j] 31 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
  have sampled:=Eval.call aS code.h9405 es
  obtain ⟨tm,em,hM⟩:=measure_eval20 P code.paths.h0 code.paths.h14 code.paths.h100 code.paths.h101 s hs
  have am:Evals P env2 [.var 3,.var 4] [stateVal s,.nat n] 12 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have measured:=Eval.call am code.h15 em
  obtain ⟨td,ed,hD⟩:=factorial_eval20 P code.h9420 n
  have ad:Evals P env3 [.var 5] [.nat n] 8 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have factorial:=Eval.call ad code.h9420 ed
  obtain ⟨tt,et,hT⟩:=threshold_eval20 P m.1 j D.1
  have aT:Evals P env4 [.var 1,.var 9,.var 0] [.nat m.1,.nat j,.nat D.1] 17 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have thresholdRun:=Eval.call aT code.h9437 et
  obtain ⟨tf,ef,hF⟩:=scored_family_eval20 P code.paths.h0 code.h9410 code.h9411 code.h9412 code.h9413
    code.h9414 code.h9415 code.h9416 code.h9430 code.h9431 code.h9432 code.h9433 code.h9434 code.h9435 G sample.1 rows.1 p threshold.1
  have af:Evals P env5 [.var 4,.var 5,.var 3,.var 8,.var 0]
      [rowsVal20 rows.1,edgesVal G,vertexListVal sample.1,.nat p,.nat threshold.1] 31 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
  have familyRun:=Eval.call af code.h9436 ef
  refine ⟨(10+tw+P.length+1)+((31+ts+P.length+1)+((12+tm+P.length+1)+
    ((8+td+P.length+1)+((17+tt+P.length+1)+(31+tf+P.length+1)+1)+1)+1)+1)+1,?_,?_⟩
  · simpa only [seedFamilyBody20,seedFamily20,rows,sample,m,D,threshold,family,env0,env1,env2,env3,env4,env5,seedVal] using
      Eval.letE weighted (Eval.letE sampled (Eval.letE measured (Eval.letE factorial (Eval.letE thresholdRun familyRun))))
  · unfold seedFamily20 seedFamilyFactor20
    dsimp only [rows,sample,m,D,threshold,family] at *
    nlinarith

def seedFamilyEntries20 : Program := [(9437,thresholdBody20),(9445,seedFamilyBody20)]
def seedFamilyProgram20 : Program := preparationProgram20++trimEntries20++markEntries20++familyEntries20++seedFamilyEntries20

theorem seed_family_code20 : SeedFamilyCode20 seedFamilyProgram20 := by
  constructor
  · constructor
    · constructor
      · constructor <;> rfl
      all_goals rfl
    all_goals rfl
  · constructor <;> rfl
  all_goals rfl

theorem seed_family_closed_eval20 {n p : Nat} (G : EGraph n) (s : State n) (hs:s.length≤3*n)
    (he:G.edges.length≤n*n) (hp:0<p) (j : Nat) (seed:Sampling.Seed p) :
    BoundedRun seedFamilyProgram20 [edgesVal G,stateVal s,.nat n,.nat p,seedVal seed,.nat j] seedFamilyBody20
      (.pair (rowsVal20 (seedFamily20 G s hp j seed).1.1) (.nat (seedFamily20 G s hp j seed).1.2))
      (seedFamilyFactor20 seedFamilyProgram20 n s.length G.edges.length p j*(seedFamily20 G s hp j seed).2) :=
  seed_family_eval20 seedFamilyProgram20 seed_family_code20 G s hs he hp j seed

end SmallDiameterColoring.D3C65.SamplingRAM20
