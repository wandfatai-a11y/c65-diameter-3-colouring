import SmallDiameterColoring.C65IdentityRAM22

namespace SmallDiameterColoring.D3C65
open Exec D3 Identity22 Gain.Physical19
open Analysis Analysis18
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
attribute [local irreducible] Identity22.program22

/-- A new ordinary algorithm obtained through identity correspondences. This
does not change the certified degree of the older ordinary algorithm. -/
theorem c65_identity_time_bound22 :
    ∃K : ℝ,0<K ∧ ∀{n : Nat} (G : EGraph n) (s : State n),s.length≤3*n → G.edges.length≤n*n →
      DiameterAtMostThree (simpleOf G) → ∃ticks,Identity22.RAMExecution22 G s ticks ∧
        (ticks:ℝ)≤K*(n+100:ℝ)^5220*weight 128849018880 (Solver18.articleMeasure18 G s) ∧
        (∀f,Identity22.solve22 G s=some f → SmallDiameterColoring.Valid G.graph (sem s) f) ∧
        ((∃f,Identity22.solve22 G s=some f) ↔ ∃f,SmallDiameterColoring.Valid G.graph (sem s) f) ∧
        (∀f g,Identity22.solve22 G s=some f → Identity22.solve22 G s=some g → f=g) ∧
        (∀cfg x y,SIM14.HeapControl14.dataStep Identity22.program22 cfg=some x →
          SIM14.HeapControl14.dataStep Identity22.program22 cfg=some y → x=y) := by
  obtain ⟨A,ram⟩:=Identity22.ram_bound22
  obtain ⟨K,kp,bound⟩:=Gain.Analysis21.gain_full_run_absorption21 A 5100 120
  refine ⟨K,kp,?_⟩
  intro n G s hs he hd
  obtain ⟨ticks,run,paid⟩:=ram G s hs he hd
  have time:=bound (Gain.Physical19.decode19 (Identity22.transformed22 G s))
    (Identity22.transformed_shadow22 G s ▸ hd) ticks paid
  have exponent:(120:ℝ)*globalExponent18=128849018880:=by norm_num [globalExponent18]
  have finalTime:(ticks:ℝ)≤K*(n+100:ℝ)^5220*weight 128849018880 (Solver18.articleMeasure18 G s) := by
    simpa only [Nat.cast_ofNat,show 5100+120=5220 by rfl,exponent,Identity22.transformed_measure22] using time
  exact ⟨ticks,run,finalTime,Identity22.solve_sound22 G s hd,Identity22.solve_complete22 G s hd,
    fun _ _ a b=>Option.some.inj (a.symm.trans b),
    fun _ _ _ a b=>Option.some.inj (a.symm.trans b)⟩

end
end SmallDiameterColoring.D3C65
