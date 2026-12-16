import SmallDiameterColoring.C65OrdinaryRAM20
import SmallDiameterColoring.C65OrdinaryControlArticleCosts20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec D3 Solver18
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

/-- The actual global RAM execution, with paid initialization and no external
operational or tariff hypothesis. The event quantity is the full source envelope. -/
theorem article_initialized_RAM_bound20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (diameter : DiameterAtMostThree (simpleOf G)) :
    ∃ticks,ArticleRAMExecution20 G s ticks ∧
      ticks≤articleRAMCoefficient20 articleRuntimeCoefficient20*
        (inputSize18 ⟨n,G,s⟩+100)^5100*(articleEvents18 G s+1)^120 := by
  exact article_initialized_RAM_bound_of_price20 G s hs he diameter articleRuntimeCoefficient20
    (article_price_full_events20 G s hs he diameter)

end SmallDiameterColoring.D3C65.OrdinaryControl20
