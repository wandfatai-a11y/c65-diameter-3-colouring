import SmallDiameterColoring.C65GainSamplingGrow21
import SmallDiameterColoring.C65GainSampleChild21
import SmallDiameterColoring.C65OrdinaryGuess19

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SamplingCost19 SamplingRAM20 Physical19 Physical20 Control21
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def phaseGain21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat)) (seeds : List (Fin n))
    (fuel : Nat) (a : Sampling.ColoringData n) : Controller18.PhaseTree18 n :=
  growGain21 initial rows fuel (sampleChildFlat21 initial seeds a).domains

def forestGain21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat)) (seeds : List (Fin n))
    (fuel : Nat) : List (Controller18.PhaseTree18 n) :=
  (Sampling.coloringsDataC seeds).1.map (phaseGain21 initial rows seeds fuel)

theorem decode_gain_phase21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat))
    (paths : Finset (Route n))
    (rep : RowsRepresent19 (shadowGraph (decode19 initial)) (encodedState (decode19 initial)) rows paths)
    (subset : ∀r∈paths,r∈selectedPaths (shadowGraph (decode19 initial)) (encodedState (decode19 initial)))
    (seeds : List (Fin n)) (a : Sampling.ColoringData n) :
    decodeGainTree21 initial (phaseGain21 initial rows seeds (mu initial.domains+1) a)=
      Phase18.phase18 (decode19 initial) seeds paths (TwoSAT.eraseColoring a.query) := by
  unfold phaseGain21
  rw [decode_gain_grow_source21 initial rows paths rep subset]
  rw [phase_flat_rebase21 initial (sampleChildFlat21 initial seeds a) (sample_child_shape21 initial seeds a).2]
  rw [sample_child_source21,gain_domain_measure21]
  rfl

/-- All physical assignments occur once in source order, including assignments
whose propagated instance is rejected before any later recursion. -/
theorem decode_gain_forest21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat))
    (paths : Finset (Route n))
    (rep : RowsRepresent19 (shadowGraph (decode19 initial)) (encodedState (decode19 initial)) rows paths)
    (subset : ∀r∈paths,r∈selectedPaths (shadowGraph (decode19 initial)) (encodedState (decode19 initial)))
    (seeds : List (Fin n)) :
    (forestGain21 initial rows seeds (mu initial.domains+1)).map (decodeGainTree21 initial)=
      Phase18.forest18 (decode19 initial) seeds paths := by
  simp only [forestGain21,List.map_map,Function.comp_def,decode_gain_phase21 initial rows paths rep subset]
  change List.map ((Phase18.phase18 (decode19 initial) seeds paths) ∘ (fun a=>TwoSAT.eraseColoring a.query))
    (Sampling.coloringsDataC seeds).1=_
  rw [←List.map_map,Sampling.coloringsDataC_value]
  rfl

theorem forest_gain_length21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat))
    (seeds : List (Fin n)) (fuel : Nat) : (forestGain21 initial rows seeds fuel).length=3^seeds.length := by
  simp only [forestGain21,List.length_map,Sampling.coloringsDataC_length]

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
