import SmallDiameterColoring.C65GainSamplingForestCost21
import SmallDiameterColoring.C65GainSamplingWholeSource21
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SamplingCost19 SamplingRAM20 Physical19 Physical20
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 1000000

theorem decode_gain_forest_visits21 {n : Nat} (initial : Flat19 n)
    (trees : List (Controller18.PhaseTree18 n)) :
    Phase18.forestVisits18 (trees.map (decodeGainTree21 initial))=forestAddresses19 trees := by
  simp only [Phase18.forestVisits18,forestAddresses19,List.map_map,Function.comp_def,decode_gain_tree_addresses21]

theorem forest_gain_visits_source21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat))
    (paths : Finset (Route n))
    (rep : RowsRepresent19 (shadowGraph (decode19 initial)) (encodedState (decode19 initial)) rows paths)
    (subset : ∀r∈paths,r∈selectedPaths (shadowGraph (decode19 initial)) (encodedState (decode19 initial)))
    (seeds : List (Fin n)) :
    forestAddresses19 (forestGain21 initial rows seeds (mu initial.domains+1))=
      Phase18.forestVisits18 (Phase18.forest18 (decode19 initial) seeds paths) := by
  rw [←decode_gain_forest_visits21 initial,decode_gain_forest21 initial rows paths rep subset]
end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
