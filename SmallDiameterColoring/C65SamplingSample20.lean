import SmallDiameterColoring.C65SamplingQueries20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Input: physical state, number of vertices, modulus, affine seed, cutoff. -/
def sampleBody20 : Expr := .letE (.call 9403 [.var 0,.var 1])
  (.call 280 [.var 0,.var 0,.var 3,.var 4,.var 5])

def samplingEntries20 : Program :=
  [(9400,Ordinary19.ternaryBody19),(9401,ternaryAdapter20),(9402,ternaryScan20),
   (9403,ternariesBody20),(9405,sampleBody20)]

def samplingProgram20 : Program := D2Program15.d2Program15++samplingEntries20

structure SampleCode20 (P : Program) : Prop where
  h0 : lookup P 0=some memPairBody
  h100 : lookup P 100=some appendBody
  h101 : lookup P 101=some rangeBody
  h277 : lookup P 277=some idxBody
  h278 : lookup P 278=some sampleScanBody
  h279 : lookup P 279=some affineTestBody
  h280 : lookup P 280=some sampleBody
  h9400 : lookup P 9400=some Ordinary19.ternaryBody19
  h9401 : lookup P 9401=some ternaryAdapter20
  h9402 : lookup P 9402=some ternaryScan20
  h9403 : lookup P 9403=some ternariesBody20

theorem sample_code20 : SampleCode20 samplingProgram20 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def sampleFactor20 (P : Program) (n p j : Nat) : Nat := ternariesFactor20 P n+
  sampleFactor P n n p j*(n*(2*n+12)+1)+2*P.length+100

theorem sample_factor_mono_labels20 (P : Program) (n k p j : Nat) (hk:k≤n) :
    sampleFactor P n k p j≤sampleFactor P n n p j := by
  unfold sampleFactor loopFactor affineFactor idxFactor scalarCeiling
  gcongr

theorem sample_eval20 {n p : Nat} (P : Program) (code:SampleCode20 P)
    (s : State n) (hp:0<p) (seed:Sampling.Seed p) (j:Nat) :
    BoundedRun P [stateVal s,.nat n,.nat p,.pair (.nat seed.1.val) (.nat seed.2.val),.nat j] sampleBody20
      (vertexListVal (sampleC19 s hp seed j).1) (sampleFactor20 P n p j*(sampleC19 s hp seed j).2) := by
  let labels:=(ternaries19 s).1
  let env0:=[stateVal s,Value.nat n,Value.nat p,Value.pair (.nat seed.1.val) (.nat seed.2.val),Value.nat j]
  let env1:=vertexListVal labels::env0
  obtain ⟨tt,ht,hT⟩:=ternaries_eval20 P code.h0 code.h100 code.h101 code.h9400 code.h9401 code.h9402 s
  have aT:Evals P env0 [.var 0,.var 1] [stateVal s,.nat n] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runT:=Eval.call aT code.h9403 ht
  obtain ⟨ts,hs,hS⟩:=sample_body_execution P code.h277 code.h278 code.h279 labels labels p hp seed j
  have aS:Evals P env1 [.var 0,.var 0,.var 3,.var 4,.var 5]
      [vertexListVal labels,vertexListVal labels,.nat p,.pair (.nat seed.1.val) (.nat seed.2.val),.nat j] 23 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
  have runS:=Eval.call aS code.h280 hs
  have same:(Sampling.sampleC labels labels p hp seed j).1=(sampleC19 s hp seed j).1 := by
    rw [sample_value19,←Sampling.sampleC_value]
    dsimp only [labels]
    rw [ternaries_value19]
  have length:labels.length≤n := ternaries_length19 s
  have old: (Sampling.sampleC labels labels p hp seed j).2≤n*(2*n+12)+1 :=
    (Sampling.sampleC_bound labels labels p hp seed j).trans (by gcongr)
  have overhead:=sample_factor_mono_labels20 P n labels.length p j length
  have sampling:=hS.trans (Nat.mul_le_mul overhead old)
  have source:(ternaries19 s).2+1≤(sampleC19 s hp seed j).2 := by
    unfold sampleC19
    dsimp only
    omega
  have positive:1≤(sampleC19 s hp seed j).2 := by omega
  refine ⟨6+tt+P.length+1+(23+ts+P.length+1)+1,?_,?_⟩
  · rw [same] at runS
    simpa only [sampleBody20,env0,env1,labels] using Eval.letE runT runS
  · unfold sampleFactor20
    nlinarith

/-- A closed application with every required procedure checked in the actual catalogue. -/
theorem sample_closed_eval20 {n p : Nat} (s : State n) (hp:0<p) (seed:Sampling.Seed p) (j:Nat) :
    BoundedRun samplingProgram20
      [stateVal s,.nat n,.nat p,.pair (.nat seed.1.val) (.nat seed.2.val),.nat j] sampleBody20
      (vertexListVal (sampleC19 s hp seed j).1)
      (sampleFactor20 samplingProgram20 n p j*(sampleC19 s hp seed j).2) :=
  sample_eval20 samplingProgram20 sample_code20 s hp seed j

end SmallDiameterColoring.D3C65.SamplingRAM20
