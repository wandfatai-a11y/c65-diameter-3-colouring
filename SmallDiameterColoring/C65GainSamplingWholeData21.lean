import SmallDiameterColoring.C65GainSamplingForest21
import SmallDiameterColoring.C65SamplingChoosePolynomial20

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Catalog20
open SamplingCost19 SamplingRAM20 Physical19 Physical20 Control21
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- The common geometric sampler acts on the explicitly supplied strong shadow;
the resulting rows then feed the table-dependent Gain forest. -/
def sampleForestGain21 {n p : Nat} (G : EGraph n) (initial : Flat19 n) (hp : 0<p) (j : Nat) :
    Option (List (Controller18.PhaseTree18 n)) :=
  match (chooseSeedC20 G initial.domains hp j).1 with
  | none => none
  | some seed =>
    let family:=seedFamily20 G initial.domains hp j seed
    let seeds:=sampleC19 initial.domains hp seed j
    some (forestGain21 initial family.1.1 seeds.1 (mu initial.domains+1))

-- Input [shadow graph, domains, n, prime, cutoff, ALL tables]. The first five
-- slots retain the verified sampling routines' exact interface.
def sampleForestGainContinue21 : Expr := .letE (.fst (.var 0))
  (.letE (.call 9445 [.var 2,.var 3,.var 4,.var 5,.var 0,.var 6])
    (.letE (.fst (.var 0))
      (.letE (.call 9405 [.var 5,.var 6,.var 7,.var 2,.var 8])
        (.letE (.call 15 [.var 6,.var 7])
          (.letE (.bin .add (.var 0) (.lit 1))
            (.letE (.call 12004 [.var 9,.var 8,.var 12,.var 3,.var 2,.var 0])
              (.pair (.var 0) .nil)))))))

def sampleForestGainBody21 : Expr := .letE (.call 9448 [.var 0,.var 1,.var 2,.var 3,.var 4])
  (.ite (.isnil (.var 0)) .nil sampleForestGainContinue21)

def sampleForestGainProgram21 : Program :=
  forestGainProgram21++chooseProgram20++[(12005,sampleForestGainBody21)]

structure WholeGainCode21 (P : Program) : Prop where
  choose : ChooseCode20 P
  forest : ForestGainCode21 P
  h14 : lookup P 14=some muScanBody
  h15 : lookup P 15=some muBody
  h9405 : lookup P 9405=some sampleBody20
  h9445 : lookup P 9445=some seedFamilyBody20
  h9448 : lookup P 9448=some chooseSeedBody20
  h12004 : lookup P 12004=some forestGainBody21

theorem whole_gain_forest_preservation21 : PreservesLookup20 forestGainProgram21 sampleForestGainProgram21 := by
  intro label body found
  exact append_preserves_lookup20 (forestGainProgram21++chooseProgram20) [(12005,sampleForestGainBody21)] label body
    (append_preserves_lookup20 forestGainProgram21 chooseProgram20 label body found)

theorem whole_gain_code21 : WholeGainCode21 sampleForestGainProgram21 := by
  constructor
  · repeat' constructor
  · constructor
    · intro label body found
      exact whole_gain_forest_preservation21 label body (forest_gain_code21.sample label body found)
    · intro label body found
      exact whole_gain_forest_preservation21 label body (forest_gain_code21.grow label body found)
    all_goals rfl
  all_goals rfl

def sampleForestGainPrice21 {n p : Nat} (P : Program) (G : EGraph n) (initial : Flat19 n) (hp : 0<p) (j : Nat) : Nat :=
  let winner:=chooseSeedC20 G initial.domains hp j
  chooseSeedFactor20 P n initial.domains.length G.edges.length p j*winner.2+1000*(P.length+1)+
    match winner.1 with
    | none => 0
    | some seed =>
      let family:=seedFamily20 G initial.domains hp j seed
      let seeds:=sampleC19 initial.domains hp seed j
      let m:=measure19 initial.domains
      let fuel:=add19 m.1 1
      seedFamilyFactor20 P n initial.domains.length G.edges.length p j*family.2+
        sampleFactor20 P n p j*seeds.2+muTime P n*m.2+fuel.2+
        forestGainPrice21 P initial family.1.1 seeds.1 fuel.1

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
