import SmallDiameterColoring.C65GainSamplingSelect21
import SmallDiameterColoring.C65GainConcrete18

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SamplingCost19 SamplingRAM20 Physical19 Physical20
open Survival Persistence Collective
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/-- Duplicated or differently ordered domain atoms are not silently identified
with the canonical mathematical list: only this proved query equivalence is used. -/
theorem gain_active_vertices21 {n : Nat} (s : Flat19 n) :
    activeVertices s.domains=activeVertices (encodedState (decode19 s)) := by
  unfold activeVertices
  apply List.filter_congr
  intro u hu
  simp only [gain_ternary_source20]

theorem gain_current_target21 {n : Nat} (s : Flat19 n) (b w : Fin n) :
    currentTarget s.domains b w=currentTarget (encodedState (decode19 s)) b w := by
  simp only [currentTarget,gain_ternary_source20]

theorem gain_live_rows21 {n : Nat} (s : Flat19 n) (rows : List (Route n×Nat)) :
    (liveRows19 s.domains rows).1=(liveRows19 (encodedState (decode19 s)) rows).1 := by
  simp only [liveRows19,Costed.filterM_value,ternary_value19,gain_ternary_source20]

theorem gain_pivot_rows21 {n : Nat} (s : Flat19 n) (rows : List (Route n×Nat)) :
    (pivotRows19 s.domains rows).1=(pivotRows19 (encodedState (decode19 s)) rows).1 := by
  simp only [pivotRows19,argmax_scan_value19,ternaries_value19]
  change (activeVertices s.domains).argmax (fun v => (sourceRows19 v rows).1)=
    (activeVertices (encodedState (decode19 s))).argmax (fun v => (sourceRows19 v rows).1)
  rw [gain_active_vertices21]

theorem gain_targets_rows21 {n : Nat} (s : Flat19 n) (v : Fin n) (rows : List (Route n×Nat)) :
    (targetsRows19 s.domains v rows).1=(targetsRows19 (encodedState (decode19 s)) v rows).1 := by
  simp only [targetsRows19,Costed.filterM_value,rangeFin19]
  apply List.filter_congr
  intro u hu
  simp only [any_value19,target_test_value19,gain_current_target21]

/-- The operational selector agrees exactly with the Gain macro selector, including
weighted argmax tie order, target migration b-to-w, and table-dependent colour. -/
theorem select_gain_rows_source21 {n : Nat} (initial current : Flat19 n)
    (rows : List (Route n×Nat)) (paths : Finset (Route n))
    (rep : RowsRepresent19 (shadowGraph (decode19 initial)) (encodedState (decode19 initial)) rows paths)
    (subset : ∀r∈paths,r∈selectedPaths (shadowGraph (decode19 initial)) (encodedState (decode19 initial))) :
    selectGainRows21 initial.domains current rows=Phase18.select18 (decode19 initial) (decode19 current) paths := by
  let G:=shadowGraph (decode19 initial)
  let s:=encodedState (decode19 initial)
  let t:=encodedState (decode19 current)
  have liveRep:=live_rows_represent19 G s t rows paths rep
  have liveSub : ∀r∈liveFamily paths Route.v Route.w (activeSet t),r∈selectedPaths G s :=
    fun r hr=>subset r (Finset.mem_filter.mp hr).1
  unfold selectGainRows21 Phase18.select18
  simp only [gain_live_rows21,gain_pivot_rows21]
  rw [←Phase18.encoded_active (decode19 current)]
  rw [pivot_rows_value19 G s _ _ liveRep liveSub]
  cases choice : bestSeed17 (activeVertices s)
      (sourceScore (liveFamily paths Route.v Route.w (activeSet t)) (routeWeight G s) Route.v) with
  | none => rfl
  | some v =>
    have sameTargets :
        (targetsRows19 current.domains v (liveRows19 t rows).1).1.toFinset=
          currentTargets (liveFamily paths Route.v Route.w (activeSet t)) t v :=
      (congrArg List.toFinset (gain_targets_rows21 current v (liveRows19 t rows).1)).trans
        (targets_value19 G s t v _ _ liveRep)
    exact congrArg (fun U => some (v,Phase18.chooseColor (decode19 current) v U)) sameTargets

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
