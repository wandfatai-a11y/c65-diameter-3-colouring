import SmallDiameterColoring.SamplingFamilyProgram15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

def reversalAdapterBody : Expr := .call 312 [contextField 1,contextField 2,contextField 0,.var 0,contextField 3,contextField 4]
def inversionRowBody : Expr := mapLoopBody 292 298
def inversionRootBody : Expr := .call 292 [contextField 2,
  exprList [.var 0,contextField 0,contextField 1,contextField 3,contextField 4]]
def inversionFlatBody : Expr := flatLoopBody 294 293

def preparedFamilyBody15 : Expr :=
  .letE (.call 294 [.var 2,exprList [.var 0,.var 1,.var 2,.var 3,.var 9]])
    (.letE (.call 296 [.var 3,exprList [.var 1,.var 2,.var 3,.var 5,.var 6,.var 7,.var 8,.var 9,.var 10]])
      (.call 100 [.var 1,.var 0]))

theorem anchor_source_length {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (r : Fin n) :
    (Exec.anchorListC g s r).1.length≤n := by
  simp only [Exec.anchorListC,Costed.filterM_value,(Exec.ofFnC_spec _).1]
  exact (List.length_filter_le _ _).trans (by simp)

theorem reversal_seed_length {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (r w : Fin n) (D : Nat) :
    (Sampling.reversalSeedsC g s r w D).1.length≤n+1 := by
  have hA := anchor_source_length g s r
  simp only [Sampling.reversalSeedsC,Costed.filterM_value,List.length_cons]
  have h := List.length_filter_le
    (fun z => decide ((Capacity.loadC (Exec.capacityAssignmentC g s r w D).1 z).1=D)) (Exec.anchorListC g s r).1
  omega

theorem accepted_seed_length {n : Nat} (labels anchors : List (Fin n)) (p : Nat) (hp : 0<p)
    (pairs : List (Sampling.Seed p × Sampling.Seed p)) (left right limit : Nat) (vs : List (Fin n))
    (hvs : vs∈(Sampling.acceptedSamplesC labels anchors p hp pairs left right limit).1) : vs.length≤n := by
  simp only [Sampling.acceptedSamplesC,Costed.filterMapM_value,Costed.lengthC_spec] at hvs
  obtain ⟨seed,hseed,hget⟩ := List.mem_filterMap.mp hvs
  split at hget
  · have heq := Option.some.inj hget
    rw [←heq]
    exact Sampling.sampleUnionPreparedC_length labels anchors p hp seed left right
  · simp at hget

theorem prepared_family_seed_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (labels : List (Fin n)) (D R p : Nat) (hp : 0<p)
    (pairs : List (Sampling.Seed p × Sampling.Seed p)) (left right : Nat) :
    ∀vs∈(Sampling.fullFamilyPreparedC g s labels D R p hp pairs left right).1,vs.length≤n+1 := by
  intro vs hvs
  simp only [Sampling.fullFamilyPreparedC,(Exec.appendC_spec _ _).1,Costed.flatMapM_value,Costed.mapM_value] at hvs
  rcases List.mem_append.mp hvs with hi|ha
  · obtain ⟨r,hr,hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi
    exact reversal_seed_length g s r w D
  · obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
    exact (accepted_seed_length labels (Exec.anchorListC g s r).1 p hp pairs left right (Sampling.K*R) vs ha).trans (by omega)

end SmallDiameterColoring.SIM14.Family15
