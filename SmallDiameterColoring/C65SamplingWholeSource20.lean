import SmallDiameterColoring.C65SamplingChoose20
import SmallDiameterColoring.C65SamplingControl20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SamplingCost19
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-- Cached-sample implementation; the numerical observer is not machine data. -/
def sampleForestC20 {n p : Nat} (G : EGraph n) (initial : State n) (hp:0<p) (j : Nat) :
    Costed.Run (Option (List (Controller18.PhaseTree18 n))) :=
  let winner:=chooseSeedC20 G initial hp j
  match winner.1 with
  | none =>(none,winner.2+1)
  | some seed =>
    let family:=seedFamily20 G initial hp j seed
    let seeds:=sampleC19 initial hp seed j
    let m:=measure19 initial
    let fuel:=add19 m.1 1
    let trees:=forestDataC19 G initial family.1.1 seeds.1 fuel.1
    (some trees.1,winner.2+family.2+seeds.2+m.2+fuel.2+trees.2+8)

theorem sample_forest_source_value20 {n p : Nat} (G : EGraph n) (initial : State n) (hp:0<p) (j : Nat) :
    (sampleForestC20 G initial hp j).1=(sampleForestC19 G initial hp j).1 := by
  unfold sampleForestC20 sampleForestC19
  dsimp only
  rw [choose_seed_value20]
  cases winner:(chooseSeed19 G initial hp j).1 with
  | none =>rfl
  | some seed =>simp only [seed_family_rows_value20]

def sampleForestContinue20 : Expr := (.letE (.fst (.var 0))
      (.letE (.call 9445 [.var 2,.var 3,.var 4,.var 5,.var 0,.var 6])
        (.letE (.fst (.var 0))
          (.letE (.call 9405 [.var 5,.var 6,.var 7,.var 2,.var 8])
            (.letE (.call 15 [.var 6,.var 7])
              (.letE (.bin .add (.var 0) (.lit 1))
                (.letE (.call 9496 [.var 7,.var 8,.var 3,.var 2,.var 9,.var 0])
                  (.pair (.var 0) .nil))))))))

def sampleForestBody20 : Expr := .letE (.call 9448 [.var 0,.var 1,.var 2,.var 3,.var 4])
  (.ite (.isnil (.var 0)) .nil sampleForestContinue20)

end SmallDiameterColoring.D3C65.SamplingRAM20
