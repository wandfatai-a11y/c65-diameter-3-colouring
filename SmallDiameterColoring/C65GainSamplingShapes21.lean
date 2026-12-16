import SmallDiameterColoring.C65GainSamplingForest21
namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SamplingCost19 SamplingRAM20 Physical19 Physical20
open Survival Persistence
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem grow_gain_exits_sublist21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat))
    (fuel : Nat) (current ds : State n) (member : ds∈(growGain21 initial rows fuel current).exits) :
    ds.Sublist current := by
  induction fuel generalizing current with
  | zero =>
    rw [growGain21.eq_def] at member
    dsimp only at member
    split_ifs at member <;> simp_all only [Controller18.PhaseTree18.exits,List.not_mem_nil,List.mem_singleton,List.Sublist.refl]
  | succ k ih =>
    rw [growGain21.eq_def] at member
    dsimp only at member
    by_cases hr : (reject19 current).1=true
    · simp only [hr,ite_true,Controller18.PhaseTree18.exits,List.not_mem_nil] at member
    simp only [hr,Bool.false_eq_true,ite_false] at member
    by_cases he : (exit19 initial.domains current).1=true
    · simp only [he,ite_true,Controller18.PhaseTree18.exits,List.mem_singleton] at member
      subst ds
      exact List.Sublist.refl _
    simp only [he,Bool.false_eq_true,ite_false] at member
    cases chosen : selectGainRows21 initial.domains (phaseFlat21 initial current) rows with
    | none =>
      simp only [chosen,Controller18.PhaseTree18.exits,List.mem_singleton] at member
      subst ds
      exact List.Sublist.refl _
    | some vc =>
      rcases vc with ⟨v,c⟩
      simp only [chosen,Controller18.PhaseTree18.exits,List.mem_append] at member
      rcases member with left | right
      · exact (ih _ left).trans (gain_short_child_shape20 (phaseFlat21 initial current) v c).1
      · exact (ih _ right).trans (gain_child_shape20 (phaseFlat21 initial current) v c).1

theorem phase_gain_exits_sublist21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat))
    (seeds : List (Fin n)) (fuel : Nat) (a : Sampling.ColoringData n) (ds : State n)
    (member : ds∈(phaseGain21 initial rows seeds fuel a).exits) : ds.Sublist initial.domains :=
  (grow_gain_exits_sublist21 initial rows fuel _ ds member).trans (Control21.sample_child_shape21 initial seeds a).1

theorem forest_gain_exits_sublist21 {n : Nat} (initial : Flat19 n) (rows : List (Route n×Nat))
    (seeds : List (Fin n)) (fuel : Nat) (ds : State n)
    (member : ds∈(forestGain21 initial rows seeds fuel).flatMap Controller18.PhaseTree18.exits) :
    ds.Sublist initial.domains := by
  simp only [forestGain21,Costed.mapM_value,List.mem_flatMap,List.mem_map] at member
  obtain ⟨tree,⟨a,ha,rfl⟩,hm⟩:=member
  exact phase_gain_exits_sublist21 initial rows seeds fuel a ds hm
end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
