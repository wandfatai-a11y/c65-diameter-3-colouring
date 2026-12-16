import SmallDiameterColoring.C65SamplingBudgetComposition19
import SmallDiameterColoring.C65ConcreteBudget18
import SmallDiameterColoring.C65GlobalWork18
import SmallDiameterColoring.C65Representation18

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 Sampling Parameters18 Controller18 Solver18

theorem sampler_cost_of_real_forest19 {n N : Nat} (G : EGraph n) (s : State n)
    (large : largeCheck18 (mu s)=true) (trees : List (PhaseTree18 n))
    (computed : ordinaryForest18 G s=some trees) (hn : n≤N)
    (hl : s.length≤3*N) (he : G.edges.length≤N*N) :
    (sampleForestC19 G s
      (show 0<primeValue18 (mu s) from
        lt_trans (quantitative18 _ large).positive (quantitative18 _ large).primeLower)
      (cutoff18 (mu s))).2≤compositionConstant19*(N+100)^48*(forestVisits18 trees+1) := by
  have q:=quantitative18 (mu s) large
  let hp : 0<primeValue18 (mu s):=lt_trans q.positive q.primeLower
  have value : (sampleForestC19 G s hp (cutoff18 (mu s))).1=some trees := by
    rw [sample_forest_value19]
    simpa only [ordinaryForest18,large,↓reduceDIte] using computed
  have seedExists : ∃seed,(chooseSeed19 G s hp (cutoff18 (mu s))).1=some seed := by
    cases h:(chooseSeed19 G s hp (cutoff18 (mu s))).1 with
    | none => simp only [sampleForestC19,h] at value; contradiction
    | some seed => exact ⟨seed,rfl⟩
  obtain ⟨seed,chosen⟩:=seedExists
  have bound:=sampled_forest_polynomial_cost19 G s hp (cutoff18 (mu s)) seed chosen hn hl he
    (q.primeUpper.trans (Nat.mul_le_mul_left 2 ((D2.mu_le_vertices s).trans hn)))
    (q.cutoffBound.trans (q.primeUpper.trans (Nat.mul_le_mul_left 2 ((D2.mu_le_vertices s).trans hn))))
  have forestEq : (forestDataC19 G s (integerFamily19 G s hp (cutoff18 (mu s)) seed).1
      (sampleC19 s hp seed (cutoff18 (mu s))).1 (mu s+1)).1=trees := by
    simpa only [sampleForestC19,chosen,measure_value19,add_value19,Option.some.injEq] using value
  rw [forestEq] at bound
  exact bound

/-- The seed, all trials and the entire attempted forest are paid by the actual
    macro event reserve. Computing the parameter values is a separate task.
    This is a source-counter theorem, not a whole-macro Eval derivation. -/
theorem sampler_direct_events19 {N : Nat} (p : Problem18) (large : largeCheck18 p.measure=true)
    (selected : Preliminary18.select18 p.graph p.state=none)
    (trees : List (PhaseTree18 p.vertices)) (computed : ordinaryForest18 p.graph p.state=some trees)
    (hn : p.vertices≤N) (hl : p.state.length≤3*N) (he : p.graph.edges.length≤N*N) :
    (sampleForestC19 p.graph p.state
      (show 0<primeValue18 p.measure from
        lt_trans (quantitative18 _ large).positive (quantitative18 _ large).primeLower)
      (cutoff18 p.measure)).2≤compositionConstant19*(N+100)^48*directEvents18 p := by
  have cost:=sampler_cost_of_real_forest19 p.graph p.state large trees computed hn hl he
  have reserve : forestVisits18 trees+1≤directEvents18 p := by
    simp only [directEvents18,large,selected,computed,↓reduceIte]
    omega
  exact cost.trans (Nat.mul_le_mul_left _ reserve)

theorem reachable_sampler_direct_events19 {initial : Problem18} (hp : Admissible18 initial)
    {fuel : Nat} {p : Problem18} (reachable : Reachable18 initial fuel p)
    (large : largeCheck18 p.measure=true) (selected : Preliminary18.select18 p.graph p.state=none) :
    (sampleForestC19 p.graph p.state
      (show 0<primeValue18 p.measure from
        lt_trans (quantitative18 _ large).positive (quantitative18 _ large).primeLower)
      (cutoff18 p.measure)).2≤compositionConstant19*(inputSize18 initial+100)^48*directEvents18 p := by
  have valid:=(reachable_invariants18 hp reachable).1
  obtain ⟨trees,computed,_⟩:=ordinary_macro_budget18 p.graph p.state valid.2.1 valid.2.2 valid.1 large
    ((Preliminary18.select_none_iff18 p.graph p.state).mp selected)
  have sizes:=reachable_input_size_bounds18 hp reachable
  exact sampler_direct_events19 p large selected trees computed sizes.1 sizes.2.1 sizes.2.2

end SmallDiameterColoring.D3C65.SamplingCost19
