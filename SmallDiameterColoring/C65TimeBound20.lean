import SmallDiameterColoring.C65OrdinaryRAMCosts20
import SmallDiameterColoring.C65FullEnvelopeOverhead20

namespace SmallDiameterColoring.D3C65
open Exec Solver18 Ordinary19 OrdinaryControl20 Analysis Analysis18 Analysis20
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-- A fixed closed program, paid input construction, physical output, halting,
soundness, completeness and determinism, with a single global RAM time bound.
The measure is taken after initial closure. No execution provider is assumed. -/
theorem c65_time_bound :
    ∃K : ℝ,0<K ∧ ∀(p : Problem18), Canonical19 p →
      D3.DiameterAtMostThree (D3.simpleOf p.graph) →
      ∃ticks : Nat,ArticleRAMExecution20 p.graph p.state ticks ∧
        (ticks:ℝ)≤K*(p.vertices+100:ℝ)^10320*
          weight 128849018880 (articleMeasure18 p.graph p.state) ∧
        (∀f,articleSolve18 p.graph p.state=some f →
          SmallDiameterColoring.Valid p.graph.graph (sem p.state) f) ∧
        ((∃f,articleSolve18 p.graph p.state=some f) ↔
          ∃f,SmallDiameterColoring.Valid p.graph.graph (sem p.state) f) ∧
        (∀f g,articleSolve18 p.graph p.state=some f →
          articleSolve18 p.graph p.state=some g → f=g) ∧
        (∀cfg x y,SIM14.HeapControl14.dataStep articleControlProgram20 cfg=some x →
          SIM14.HeapControl14.dataStep articleControlProgram20 cfg=some y → x=y) :=by
  obtain ⟨K,kp,bound⟩:=full_run_absorption20 (articleRAMCoefficient20 articleRuntimeCoefficient20) 5100 120
  refine ⟨K,kp,?_⟩
  intro p canonical diameter
  obtain ⟨ticks,execution,paid⟩:=article_initialized_RAM_bound20 p.graph p.state
    canonical.1 canonical.2 diameter
  have time:=bound p canonical diameter ticks paid
  have exponent:(120:ℝ)*globalExponent18=128849018880:=by
    norm_num [globalExponent18]
  have finalTime:(ticks:ℝ)≤K*(p.vertices+100:ℝ)^10320*
      weight 128849018880 (articleMeasure18 p.graph p.state):=by
    simpa only [Nat.cast_ofNat,show 2*5100+120=10320 by rfl,exponent] using time
  exact ⟨ticks,execution,finalTime,articleSolve_sound18 p.graph p.state diameter,
    articleSolve_decides18 p.graph p.state diameter,
    articleSolve_deterministic18 p.graph p.state,
    fun _ _ _ hx hy => Option.some.inj (hx.symm.trans hy)⟩

end
end SmallDiameterColoring.D3C65
