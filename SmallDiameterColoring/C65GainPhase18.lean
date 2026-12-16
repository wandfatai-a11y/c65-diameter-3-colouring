import SmallDiameterColoring.C65GainMacro18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 Survival Persistence
open SmallDiameterColoring.C65.Geometry17
open scoped BigOperators

theorem surviving_phase_progress {n : Nat} (I J : Instance n)
    (seeds : List (Fin n)) (guess : Coloring n)
    (shrinks : ∀u,J.dom u⊆(samplePin I seeds guess).dom u)
    (tables : J.forbidden=I.forbidden) (closed : Closed J)
    (hne : ∀u,(J.dom u).Nonempty) (hm : 0<(ternarySet I).card)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths (shadowGraph I) (encodedState I))
    (marked : ∀r∈paths,∃x∈seeds,(shadowGraph I).graph.Adj x r.a)
    (a D0 : ℚ) (ha : 0<a) (initialMass : a≤∑r∈paths,routeWeight (shadowGraph I) (encodedState I) r)
    (cap : ∀u,endpointLoad17 paths (routeWeight (shadowGraph I) (encodedState I)) Route.v Route.w u≤D0)
    (smallLoss : (((activeSet (encodedState I)\activeSet (encodedState J)).card:ℚ)*D0)≤a/2) :
    let live := liveFamily paths Route.v Route.w (activeSet (encodedState J))
    ∃v, bestSeed17 (activeVertices (encodedState I)) (sourceScore live (routeWeight (shadowGraph I) (encodedState I)) Route.v)=some v ∧
      Ternary (encodedState J) v ∧
      (let targets := currentTargets live (encodedState J) v
       let c := chooseColor J v targets
       (∀f,Models J f ↔
         Models (shortChild J v c) f ∨
         Models (child J v c) f) ∧
       (ternarySet (shortChild J v c)).card+1≤(ternarySet J).card ∧
       (rejected (child J v c)=false →
         a≤12*((ternarySet I).card:ℚ)*(((ternarySet J).card-(ternarySet (child J v c)).card:Nat):ℚ))) := by
  let live := liveFamily paths Route.v Route.w (activeSet (encodedState J))
  have ends : ∀r∈paths,r.v∈activeSet (encodedState I) ∧ r.w∈activeSet (encodedState I) := by
    intro r hr
    have valid := selected_valid (shadowGraph I) (encodedState I) r (subset r hr)
    exact ⟨List.mem_toFinset.mpr ((mem_activeVertices (encodedState I) r.v).mpr valid.1),
      List.mem_toFinset.mpr ((mem_activeVertices (encodedState I) r.w).mpr valid.2.2.2.1)⟩
  have mass := surviving_mass paths (routeWeight (shadowGraph I) (encodedState I)) Route.v Route.w
    (activeSet (encodedState I)) (activeSet (encodedState J)) ends
    (fun r _ => selected_weight_nonneg (shadowGraph I) (encodedState I) r) D0 (fun u _ => cap u)
  have liveMass : a/2≤∑r∈live,routeWeight (shadowGraph I) (encodedState I) r := by change _≤∑r∈live,_ at mass; linarith
  have sub : ∀r∈live,r∈selectedPaths (shadowGraph I) (encodedState I) := by
    intro r hr
    exact subset r (Finset.mem_filter.mp hr).1
  have alive : ∀r∈live,Ternary (encodedState J) r.v ∧ Ternary (encodedState J) r.w := by
    intro r hr
    obtain ⟨_,hv,hw⟩ := Finset.mem_filter.mp hr
    exact ⟨(mem_activeVertices (encodedState J) r.v).mp (List.mem_toFinset.mp hv),
      (mem_activeVertices (encodedState J) r.w).mp (List.mem_toFinset.mp hw)⟩
  have mark : ∀r∈live,∃x∈seeds,(shadowGraph I).graph.Adj x r.a :=
    fun r hr => marked r (Finset.mem_filter.mp hr).1
  obtain ⟨v,choice,full,massBound,cover,short,long⟩ := live_family_collective_progress I J
    seeds guess shrinks tables closed hne hm live sub alive mark (by linarith [liveMass])
  refine ⟨v,choice,full,cover,short,?_⟩
  intro childSurvives
  have drop := long childSurvives
  let count := (currentTargets live (encodedState J) v).card
  let childMeasure := (ternarySet (child J v (chooseColor J v (currentTargets live (encodedState J) v)))).card
  have third : count≤3*ceilThird count := (ceilThird_le_iff count (ceilThird count)).mp (le_refl _)
  have countDrop : count≤3*((ternarySet J).card-childMeasure) := by
    change childMeasure+ceilThird count≤(ternarySet J).card at drop
    omega
  have rational : (count:ℚ)≤3*(((ternarySet J).card-childMeasure:Nat):ℚ) := by exact_mod_cast countDrop
  have nonneg : (0:ℚ)≤(ternarySet I).card := Nat.cast_nonneg _
  have paid := mul_le_mul_of_nonneg_left rational (show (0:ℚ)≤4*((ternarySet I).card:ℚ) by positivity)
  change (∑r∈live,routeWeight (shadowGraph I) (encodedState I) r)≤2*((ternarySet I).card:ℚ)*(count:ℚ) at massBound
  change a≤12*((ternarySet I).card:ℚ)*(((ternarySet J).card-childMeasure:Nat):ℚ)
  nlinarith [paid,liveMass,massBound]

theorem concrete_phase_progress {n : Nat} (I J : Instance n)
    (seeds : List (Fin n)) (guess : Coloring n)
    (shrinks : ∀u,J.dom u⊆(samplePin I seeds guess).dom u)
    (tables : J.forbidden=I.forbidden) (closed : Closed J)
    (hne : ∀u,(J.dom u).Nonempty) (hm : 0<(ternarySet I).card)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths (shadowGraph I) (encodedState I))
    (marked : ∀r∈paths,∃x∈seeds,(shadowGraph I).graph.Adj x r.a)
    (p : ℚ) (hp : 0<p) (q : Nat) (margin : (q:ℚ)≤16*((ternarySet I).card:ℚ)*p)
    (initialMass : ((ternarySet I).card:ℚ)^2*p/32≤∑r∈paths,routeWeight (shadowGraph I) (encodedState I) r)
    (cap : ∀u,endpointLoad17 paths (routeWeight (shadowGraph I) (encodedState I)) Route.v Route.w u≤64*((ternarySet I).card:ℚ)*p)
    (smallLoss : 8192*(activeSet (encodedState I)\activeSet (encodedState J)).card≤(ternarySet I).card) :
    let live := liveFamily paths Route.v Route.w (activeSet (encodedState J))
    ∃v, bestSeed17 (activeVertices (encodedState I)) (sourceScore live (routeWeight (shadowGraph I) (encodedState I)) Route.v)=some v ∧
      Ternary (encodedState J) v ∧
      (let targets := currentTargets live (encodedState J) v
       let c := chooseColor J v targets
       (∀f,Models J f ↔
         Models (shortChild J v c) f ∨
         Models (child J v c) f) ∧
       (ternarySet (shortChild J v c)).card+1≤(ternarySet J).card ∧
       (rejected (child J v c)=false →
         q≤6144*((ternarySet J).card-(ternarySet (child J v c)).card))) := by
  let m : ℚ := (ternarySet I).card
  let a : ℚ := m^2*p/32
  have mpos : 0<m := by dsimp [m]; exact_mod_cast hm
  have apos : 0<a := by dsimp [a]; positivity
  have loss : (8192:ℚ)*((activeSet (encodedState I)\activeSet (encodedState J)).card:ℚ)≤m := by
    dsimp [m]
    exact_mod_cast smallLoss
  have lossPaid := mul_le_mul_of_nonneg_right loss (show (0:ℚ)≤m*p by positivity)
  have budget : ((activeSet (encodedState I)\activeSet (encodedState J)).card:ℚ)*(64*m*p)≤a/2 := by
    dsimp [a]
    nlinarith [lossPaid,show (0:ℚ)≤m^2*p by positivity]
  obtain ⟨v,choice,full,cover,short,long⟩ := surviving_phase_progress I J seeds guess
    shrinks tables closed hne hm paths subset marked a (64*m*p) apos initialMass cap budget
  refine ⟨v,choice,full,cover,short,?_⟩
  intro survives
  have progress := long survives
  let delta := (ternarySet J).card-(ternarySet (child J v
    (chooseColor J v (currentTargets (liveFamily paths Route.v Route.w (activeSet (encodedState J))) (encodedState J) v)))).card
  change a≤12*m*(delta:ℚ) at progress
  have cancel : m*(m*p)≤m*(384*(delta:ℚ)) := by dsimp [a] at progress; nlinarith
  have gain := (mul_le_mul_left mpos).mp cancel
  have qbound : (q:ℚ)≤6144*(delta:ℚ) := by change (q:ℚ)≤16*m*p at margin; linarith
  exact_mod_cast qbound


end SmallDiameterColoring.D3C65.Gain.Phase18
