import SmallDiameterColoring.C65SamplingWholePolynomial20
import SmallDiameterColoring.C65SamplingProxyBudget20
import SmallDiameterColoring.C65OrdinaryCanonical19

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec SIM14 SIM14.Propagation SamplingCost19 Solver18 Parameters18 Ordinary19
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def macroEvalCoefficient20 : Nat :=
  wholeFactorConstant20*(wholeProgram20.length+1)*(compositionConstant19+proxyOverhead20)

private theorem macro_cost_product20 (A B C Z V : Nat) :
    (A*B*Z^120)*(C*Z^50*V)=(A*B*C)*Z^170*V := by ring

/-- A closed operational run of the entire ordinary sampling forest, charged
to its actual source event reserve. Parameter computation is a separate caller. -/
theorem reachable_sample_forest_eval20 {initial : Problem18} (hp : Admissible18 initial)
    (canonical : Canonical19 initial) {fuel : Nat} {p : Problem18}
    (reachable : Reachable18 initial fuel p) (large : largeCheck18 p.measure=true)
    (quiet : Preliminary18.select18 p.graph p.state=none) :
    BoundedRun wholeProgram20
      [edgesVal p.graph,stateVal p.state,.nat p.vertices,.nat (primeValue18 p.measure),.nat (cutoff18 p.measure)]
      sampleForestBody20
      (optionEnc20 (fun trees => listVal (trees.map treeVal20))
        (sampleForestC19 p.graph p.state
          (show 0<primeValue18 p.measure from
            lt_trans (quantitative18 _ large).positive (quantitative18 _ large).primeLower)
          (cutoff18 p.measure)).1)
      (macroEvalCoefficient20*(inputSize18 initial+100)^170*directEvents18 p) := by
  have q:=quantitative18 p.measure large
  have pp : 0<primeValue18 p.measure := lt_trans q.positive q.primeLower
  have sizes:=reachable_input_size_bounds18 hp reachable
  have physical:=reachable_canonical19 hp canonical reachable
  have prime:=q.primeUpper.trans (Nat.mul_le_mul_left 2 ((D2.mu_le_vertices p.state).trans sizes.1))
  have cutoff:=q.cutoffBound.trans prime
  obtain ⟨t,ev,bt⟩:=sample_forest_polynomial_factor_eval20 wholeProgram20 whole_code20
    p.graph p.state physical.1 physical.2 pp (cutoff18 p.measure) (inputSize18 initial)
    sizes.1 sizes.2.1 sizes.2.2 prime cutoff
  have proxy:=reachable_proxy_direct_events20 hp reachable large quiet
  refine ⟨t,ev,bt.trans ?_⟩
  exact (Nat.mul_le_mul_left _ proxy).trans (le_of_eq (macro_cost_product20 _ _ _ _ _))

end SmallDiameterColoring.D3C65.SamplingRAM20
