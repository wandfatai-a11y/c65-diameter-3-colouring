import SmallDiameterColoring.C65GainRAMCosts21
import SmallDiameterColoring.C65GainFullEnvelope21

namespace SmallDiameterColoring.D3C65.Gain
open Exec Physical19 Control21 Solver18 Analysis21
open SmallDiameterColoring.D3C65.Analysis SmallDiameterColoring.D3C65.Analysis18
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

attribute [local irreducible] gainControlProgram21

/-- End-to-end tariffed-RAM theorem. All imported operational and cost components
are instantiated constructively. The fixed program has paid input construction,
physical output and a deterministic observer-free RAM execution. -/
theorem c65g_time_bound :
    ∃K : ℝ,0<K ∧ ∀{n : Nat} (s : Flat19 n),CanonicalFlat21 s →
      D3.DiameterAtMostThree (strongShadow (decode19 s)) →
      ∃ticks : Nat,GainArticleRAMExecution21 s ticks ∧
        (ticks:ℝ)≤K*(n+100:ℝ)^5220*
          weight 128849018880 (articleMeasure18 (decode19 s)) ∧
        (∀f,articleSolve18 (decode19 s)=some f → Models (decode19 s) f) ∧
        ((∃f,articleSolve18 (decode19 s)=some f) ↔ ∃f,Models (decode19 s) f) ∧
        (∀f g,articleSolve18 (decode19 s)=some f → articleSolve18 (decode19 s)=some g → f=g) ∧
        (∀cfg x y,SIM14.HeapControl14.dataStep gainControlProgram21 cfg=some x →
          SIM14.HeapControl14.dataStep gainControlProgram21 cfg=some y → x=y) := by
  obtain ⟨A,ramBound⟩:=gain_article_initialized_RAM_bound21
  obtain ⟨K,kp,bound⟩:=gain_full_run_absorption21 A 5100 120
  refine ⟨K,kp,?_⟩
  intro n s cap diameter
  obtain ⟨ticks,execution,paid⟩:=ramBound s cap diameter
  have time:=bound (decode19 s) diameter ticks paid
  have exponent:(120:ℝ)*globalExponent18=128849018880:=by norm_num [globalExponent18]
  have finalTime:(ticks:ℝ)≤K*(n+100:ℝ)^5220*
      weight 128849018880 (articleMeasure18 (decode19 s)) := by
    simpa only [Nat.cast_ofNat,show 5100+120=5220 by rfl,exponent] using time
  exact ⟨ticks,execution,finalTime,articleSolve_sound18 (decode19 s) diameter,
    articleSolve_decides18 (decode19 s) diameter,articleSolve_deterministic18 (decode19 s),
    fun _ _ _ hx hy=>Option.some.inj (hx.symm.trans hy)⟩

end
end SmallDiameterColoring.D3C65.Gain
