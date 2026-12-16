import SmallDiameterColoring.C65GainCollective18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 Survival Persistence
open SmallDiameterColoring.C65.Geometry17
open scoped BigOperators

theorem live_family_collective_progress {n : Nat} (I J : Instance n)
    (seeds : List (Fin n)) (guess : Coloring n)
    (shrinks : ∀u,J.dom u⊆(samplePin I seeds guess).dom u)
    (tables : J.forbidden=I.forbidden) (closed : Closed J)
    (hne : ∀u,(J.dom u).Nonempty) (hm : 0<(ternarySet I).card)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths (shadowGraph I) (encodedState I))
    (live : ∀r∈paths,Ternary (encodedState J) r.v ∧ Ternary (encodedState J) r.w)
    (marked : ∀r∈paths,∃x∈seeds,(shadowGraph I).graph.Adj x r.a)
    (positive : (0:ℚ)<∑r∈paths,routeWeight (shadowGraph I) (encodedState I) r) :
    ∃v, bestSeed17 (activeVertices (encodedState I)) (sourceScore paths (routeWeight (shadowGraph I) (encodedState I)) Route.v)=some v ∧
      Ternary (encodedState J) v ∧
      (∑r∈paths,routeWeight (shadowGraph I) (encodedState I) r)≤
        2*((ternarySet I).card:ℚ)*((currentTargets paths (encodedState J) v).card:ℚ) ∧
      (let U := currentTargets paths (encodedState J) v
       let c := chooseColor J v U
       (∀f,Models J f ↔
         Models (shortChild J v c) f ∨
         Models (child J v c) f) ∧
       (ternarySet (shortChild J v c)).card+1≤(ternarySet J).card ∧
       (rejected (child J v c)=false →
         (ternarySet (child J v c)).card+ceilThird U.card≤(ternarySet J).card)) := by
  have measureI := encodedState_measure I
  have nonempty : activeVertices (encodedState I)≠[] := by
    have length := activeVertices_length (encodedState I)
    intro empty
    rw [empty] at length
    simp only [List.length_nil] at length
    rw [measureI] at length
    omega
  have covered : ∀r∈paths,r.v∈activeVertices (encodedState I) := by
    intro r hr
    exact (mem_activeVertices (encodedState I) r.v).mpr (selected_valid (shadowGraph I) (encodedState I) r (subset r hr)).1
  obtain ⟨v,choice,member,mean⟩ := best_source_mass (activeVertices (encodedState I))
    ((finRange_nodup n).filter _) nonempty paths (routeWeight (shadowGraph I) (encodedState I)) Route.v covered
  have vFull : Ternary (encodedState J) v := by
    by_contra notFull
    have zeroScore : sourceScore paths (routeWeight (shadowGraph I) (encodedState I)) Route.v v=0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have different : r.v≠v := by
        intro eq
        exact notFull (eq ▸ (live r hr).1)
      simp [different]
    rw [zeroScore,mul_zero] at mean
    linarith
  have targetFull : ∀u∈currentTargets paths (encodedState J) v,Ternary (encodedState J) u := by
    intro u hu
    obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp hu
    have original := (Finset.mem_filter.mp hr).1
    have actual : Ternary (encodedState J) (currentTarget (encodedState J) r.b r.w) := by
      by_cases hb : Ternary (encodedState J) r.b
      · simpa only [currentTarget,hb,if_true] using hb
      · simpa only [currentTarget,hb,if_false] using (live r original).2
    rw [←eq]
    exact actual
  have targetAvailable : ∀u∈currentTargets paths (encodedState J) v,Dest (shadowGraph I) (encodedState J) v u ∨ Dest3 (shadowGraph I) (encodedState J) v u := by
    intro u hu
    obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp hu
    obtain ⟨original,sourceEq⟩ := Finset.mem_filter.mp hr
    obtain ⟨_,_,_,_,hva,hab,hbw,nodup⟩ := selected_valid (shadowGraph I) (encodedState I) r (subset r original)
    change [r.v,r.a,r.b,r.w].Nodup at nodup
    have forbidden := (List.nodup_cons.mp nodup).1
    have vb : r.v≠r.b := by intro h; exact forbidden (by simp [h])
    have vw : r.v≠r.w := by intro h; exact forbidden (by simp [h])
    have actual := marked_live_route I J seeds guess shrinks tables closed hne
      r.v r.a r.b r.w (live r original).1 (live r original).2 vb vw hva hab hbw (marked r original)
    rw [sourceEq,eq] at actual
    exact actual
  have mass := outgoing_mass_le_two_targets (shadowGraph I) (encodedState I) (encodedState J) paths subset v
  have scoreEq : sourceScore paths (routeWeight (shadowGraph I) (encodedState I)) Route.v v=
      ∑r∈paths.filter (fun r => r.v=v),routeWeight (shadowGraph I) (encodedState I) r := by
    rw [Finset.sum_filter]
    rfl
  rw [activeVertices_length,encodedState_measure,scoreEq] at mean
  have factor : (0:ℚ)≤(ternarySet I).card := Nat.cast_nonneg _
  have budget := mean.trans (mul_le_mul_of_nonneg_left mass factor)
  refine ⟨v,choice,vFull,?_,collective_branch_contract J v ((encodedState_ternary J v).mp vFull) _
    (by intro u hu; rw [←encoded_active]; exact List.mem_toFinset.mpr ((mem_activeVertices _ u).mpr (targetFull u hu)))
    (by simpa only [same_shadow I J tables] using targetAvailable)⟩
  nlinarith [budget]


end SmallDiameterColoring.D3C65.Gain.Phase18
