import SmallDiameterColoring.C65SampleController18
import SmallDiameterColoring.C65Quiet18

namespace SmallDiameterColoring.D3C65.Controller18
open Exec D3 Sampling Survival Parameters18
open SmallDiameterColoring.C65.Geometry17

/-- Closed deterministic selection: integer parameters, prime supplier, seed, guesses and both subtrees. -/
def ordinaryForest18 {n : Nat} (G : EGraph n) (initial : State n) : Option (List (PhaseTree18 n)) :=
  if large : largeCheck18 (mu initial)=true then
    sampleForest18 G initial
      (show 0<primeValue18 (mu initial) from
        lt_trans (quantitative18 _ large).positive (quantitative18 _ large).primeLower)
      (cutoff18 (mu initial))
  else none

theorem ordinary_phase_concrete18 {n : Nat} (G : EGraph n) (initial : State n)
    (hs : Saturated G initial) (hr : reject initial=false)
    (hd : DiameterAtMostThree (simpleOf G)) (large : largeCheck18 (mu initial)=true)
    (quiet : quietCheck18 G initial=true) :
    ∃seeds paths trees,
      seeds.length≤cutoff18 (mu initial) ∧
      Ready18 G initial seeds paths (sampleRate18 (mu initial)) (q18 (mu initial)) ∧
      ordinaryForest18 G initial=some trees ∧ trees=forest18 G initial seeds paths ∧
      trees.length=3^seeds.length ∧
      (∀f,Valid G.graph (sem initial) f ↔ ∃t∈trees,∃s∈t.exits,Valid G.graph (sem s) f) ∧
      (∀t∈trees,∀s∈t.exits, Saturated G s ∧ reject s=false ∧
        Restricts (sem s) (sem initial) ∧ mu initial<8192*lost18 initial s) := by
  have data := phase_ready18 G initial hs hr hd large quiet
  have quant := data.quantitative
  obtain ⟨seed,chosen,member,size,ready⟩ := concrete_controller_ready18 G initial quant.modulus
    quant.primeLower.le quant.positive (cutoff18 (mu initial)) quant.cutoffPositive quant.cutoffBound
    (6*longThreshold18 (mu initial)) (delta18 (mu initial)) (6*longThreshold18 (mu initial))
    data.quietE data.quietD (le_refl _) (quant.thresholds.trans (by omega)) quant.loadScale
    data.abundance data.sparse (q18 (mu initial)) (by have:=quant.qLower; omega) quant.margin
  let seeds := sample initial (primeValue18 (mu initial))
    (by have:=quant.primeLower; omega) (ternaryVertices initial) seed (cutoff18 (mu initial))
  let paths := goodFamily17 G initial (by have:=quant.primeLower; omega) (cutoff18 (mu initial)) seed
    (64*(mu initial:ℚ)*sampleRate18 (mu initial))
  let trees := forest18 G initial seeds paths
  have ready' : Ready18 G initial seeds paths (sampleRate18 (mu initial)) (q18 (mu initial)) := ready
  refine ⟨seeds,paths,trees,size,ready',?_,rfl,forest_length18 G initial seeds paths,
    forest_coverage18 G initial seeds paths _ _ ready',?_⟩
  · rw [ordinaryForest18,dif_pos large]
    unfold sampleForest18
    rw [chosen]
    rfl
  · intro t ht s hst
    obtain ⟨⟨guess,hg,cert⟩,bound⟩ := forest_certified18 G initial seeds paths _ _ ready' t ht
    obtain ⟨inv,notRejected,progress⟩ := cert.exit_spec s hst
    refine ⟨inv.2,notRejected,?_,progress⟩
    intro u c h
    exact ((pin_sem initial seeds guess u c).mp (inv.1 u c h)).1

end SmallDiameterColoring.D3C65.Controller18
