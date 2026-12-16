import SmallDiameterColoring.C65TargetLoads17
import SmallDiameterColoring.C65Collective17

namespace SmallDiameterColoring.D3C65.Macro
open Exec D3 Survival Persistence Collective
open SmallDiameterColoring.C65.Geometry17
open scoped BigOperators

-- The selected/trimmed family and the original graph remain fixed. This
-- theorem produces the executable pivot and colour from current data.
theorem live_family_collective_progress {n : Nat} (G : EGraph n) (initial current : State n)
    (seeds : List (Fin n)) (guess : Coloring n)
    (restrict : Restricts (sem current) (sem (pin initial seeds guess)))
    (hs : Saturated G current) (hr : reject current=false) (hm : 0<mu initial)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths G initial)
    (live : ∀r∈paths,Ternary current r.v ∧ Ternary current r.w)
    (marked : ∀r∈paths,∃x∈seeds,G.graph.Adj x r.a)
    (positive : (0:ℚ)<∑r∈paths,routeWeight G initial r) :
    ∃v, bestSeed17 (activeVertices initial) (sourceScore paths (routeWeight G initial) Route.v)=some v ∧
      Ternary current v ∧
      (∑r∈paths,routeWeight G initial r)≤
        2*(mu initial:ℚ)*((currentTargets paths current v).card:ℚ) ∧
      (let U := currentTargets paths current v
       let c := chooseColor G current v U
       (∀f,SmallDiameterColoring.Valid G.graph (sem current) f ↔
         SmallDiameterColoring.Valid G.graph (sem (shortChild G current v c)) f ∨
         SmallDiameterColoring.Valid G.graph (sem (child G current v c)) f) ∧
       mu (shortChild G current v c)+1≤mu current ∧
       (reject (child G current v c)=false →
         mu (child G current v c)+ceilThird U.card≤mu current)) := by
  have nonempty : activeVertices initial≠[] := by
    have length := activeVertices_length initial
    intro empty
    rw [empty] at length
    simp only [List.length_nil] at length
    omega
  have covered : ∀r∈paths,r.v∈activeVertices initial := by
    intro r hr
    exact (mem_activeVertices initial r.v).mpr (selected_valid G initial r (subset r hr)).1
  obtain ⟨v,choice,member,mean⟩ := best_source_mass (activeVertices initial)
    ((finRange_nodup n).filter _) nonempty paths (routeWeight G initial) Route.v covered
  have vFull : Ternary current v := by
    by_contra notFull
    have zeroScore : sourceScore paths (routeWeight G initial) Route.v v=0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have different : r.v≠v := by
        intro eq
        exact notFull (eq ▸ (live r hr).1)
      simp [different]
    rw [zeroScore,mul_zero] at mean
    linarith
  have targetFull : ∀u∈currentTargets paths current v,Ternary current u := by
    intro u hu
    obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp hu
    have original := (Finset.mem_filter.mp hr).1
    have actual : Ternary current (currentTarget current r.b r.w) := by
      by_cases hb : Ternary current r.b
      · simpa only [currentTarget,hb,if_true] using hb
      · simpa only [currentTarget,hb,if_false] using (live r original).2
    rw [←eq]
    exact actual
  have rejectCurrent := hr
  have targetAvailable : ∀u∈currentTargets paths current v,Dest G current v u ∨ Dest3 G current v u := by
    intro u hu
    obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp hu
    obtain ⟨original,sourceEq⟩ := Finset.mem_filter.mp hr
    obtain ⟨_,_,_,_,hva,hab,hbw,nodup⟩ := selected_valid G initial r (subset r original)
    change [r.v,r.a,r.b,r.w].Nodup at nodup
    have forbidden := (List.nodup_cons.mp nodup).1
    have vb : r.v≠r.b := by intro h; exact forbidden (by simp [h])
    have vw : r.v≠r.w := by intro h; exact forbidden (by simp [h])
    have actual := marked_live_route G initial current seeds guess restrict hs rejectCurrent
      r.v r.a r.b r.w (live r original).1 (live r original).2 vb vw hva hab hbw (marked r original)
    rw [sourceEq,eq] at actual
    exact actual
  have mass := outgoing_mass_le_two_targets G initial current paths subset v
  have scoreEq : sourceScore paths (routeWeight G initial) Route.v v=
      ∑r∈paths.filter (fun r => r.v=v),routeWeight G initial r := by
    rw [Finset.sum_filter]
    rfl
  rw [activeVertices_length,scoreEq] at mean
  have factor : (0:ℚ)≤mu initial := Nat.cast_nonneg _
  have budget := mean.trans (mul_le_mul_of_nonneg_left mass factor)
  refine ⟨v,choice,vFull,?_,collective_branch_contract G current v vFull _ targetFull targetAvailable⟩
  nlinarith [budget]

end SmallDiameterColoring.D3C65.Macro
