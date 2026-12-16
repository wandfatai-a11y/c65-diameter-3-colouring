import SmallDiameterColoring.C65MacroProgress17

namespace SmallDiameterColoring.D3C65.Macro
open Exec D3 Survival Persistence Collective
open SmallDiameterColoring.C65.Geometry17
open scoped BigOperators

-- L10--L11 composed: endpoint losses include the sampled pins themselves.
-- No path is retired merely because its second interior became binary.
theorem surviving_phase_progress {n : Nat} (G : EGraph n) (initial current : State n)
    (seeds : List (Fin n)) (guess : Coloring n)
    (restrict : Restricts (sem current) (sem (pin initial seeds guess)))
    (hs : Saturated G current) (hr : reject current=false) (hm : 0<mu initial)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths G initial)
    (marked : ∀r∈paths,∃x∈seeds,G.graph.Adj x r.a)
    (a D0 : ℚ) (ha : 0<a) (initialMass : a≤∑r∈paths,routeWeight G initial r)
    (cap : ∀u,endpointLoad17 paths (routeWeight G initial) Route.v Route.w u≤D0)
    (smallLoss : (((activeSet initial\activeSet current).card:ℚ)*D0)≤a/2) :
    let live := liveFamily paths Route.v Route.w (activeSet current)
    ∃v, bestSeed17 (activeVertices initial) (sourceScore live (routeWeight G initial) Route.v)=some v ∧
      Ternary current v ∧
      (let targets := currentTargets live current v
       let c := chooseColor G current v targets
       (∀f,SmallDiameterColoring.Valid G.graph (sem current) f ↔
         SmallDiameterColoring.Valid G.graph (sem (shortChild G current v c)) f ∨
         SmallDiameterColoring.Valid G.graph (sem (child G current v c)) f) ∧
       mu (shortChild G current v c)+1≤mu current ∧
       (reject (child G current v c)=false →
         a≤12*(mu initial:ℚ)*((mu current-mu (child G current v c):Nat):ℚ))) := by
  let live := liveFamily paths Route.v Route.w (activeSet current)
  have ends : ∀r∈paths,r.v∈activeSet initial ∧ r.w∈activeSet initial := by
    intro r hr
    have valid := selected_valid G initial r (subset r hr)
    exact ⟨List.mem_toFinset.mpr ((mem_activeVertices initial r.v).mpr valid.1),
      List.mem_toFinset.mpr ((mem_activeVertices initial r.w).mpr valid.2.2.2.1)⟩
  have mass := surviving_mass paths (routeWeight G initial) Route.v Route.w
    (activeSet initial) (activeSet current) ends
    (fun r _ => selected_weight_nonneg G initial r) D0 (fun u _ => cap u)
  have liveMass : a/2≤∑r∈live,routeWeight G initial r := by change _≤∑r∈live,_ at mass; linarith
  have sub : ∀r∈live,r∈selectedPaths G initial := by
    intro r hr
    exact subset r (Finset.mem_filter.mp hr).1
  have alive : ∀r∈live,Ternary current r.v ∧ Ternary current r.w := by
    intro r hr
    obtain ⟨_,hv,hw⟩ := Finset.mem_filter.mp hr
    exact ⟨(mem_activeVertices current r.v).mp (List.mem_toFinset.mp hv),
      (mem_activeVertices current r.w).mp (List.mem_toFinset.mp hw)⟩
  have mark : ∀r∈live,∃x∈seeds,G.graph.Adj x r.a :=
    fun r hr => marked r (Finset.mem_filter.mp hr).1
  obtain ⟨v,choice,full,massBound,cover,short,long⟩ := live_family_collective_progress G initial current
    seeds guess restrict hs hr hm live sub alive mark (by linarith [liveMass])
  refine ⟨v,choice,full,cover,short,?_⟩
  intro childSurvives
  have drop := long childSurvives
  let count := (currentTargets live current v).card
  let childMeasure := mu (child G current v (chooseColor G current v (currentTargets live current v)))
  have third : count≤3*ceilThird count := (ceilThird_le_iff count (ceilThird count)).mp (le_refl _)
  have countDrop : count≤3*(mu current-childMeasure) := by
    change childMeasure+ceilThird count≤mu current at drop
    omega
  have rational : (count:ℚ)≤3*((mu current-childMeasure:Nat):ℚ) := by exact_mod_cast countDrop
  have nonneg : (0:ℚ)≤mu initial := Nat.cast_nonneg _
  have paid := mul_le_mul_of_nonneg_left rational (show (0:ℚ)≤4*(mu initial:ℚ) by positivity)
  change (∑r∈live,routeWeight G initial r)≤2*(mu initial:ℚ)*(count:ℚ) at massBound
  change a≤12*(mu initial:ℚ)*((mu current-childMeasure:Nat):ℚ)
  nlinarith [paid,liveMass,massBound]

theorem concrete_phase_progress {n : Nat} (G : EGraph n) (initial current : State n)
    (seeds : List (Fin n)) (guess : Coloring n)
    (restrict : Restricts (sem current) (sem (pin initial seeds guess)))
    (hs : Saturated G current) (hr : reject current=false) (hm : 0<mu initial)
    (paths : Finset (Route n)) (subset : ∀r∈paths,r∈selectedPaths G initial)
    (marked : ∀r∈paths,∃x∈seeds,G.graph.Adj x r.a)
    (p : ℚ) (hp : 0<p) (q : Nat) (margin : (q:ℚ)≤16*(mu initial:ℚ)*p)
    (initialMass : (mu initial:ℚ)^2*p/32≤∑r∈paths,routeWeight G initial r)
    (cap : ∀u,endpointLoad17 paths (routeWeight G initial) Route.v Route.w u≤64*(mu initial:ℚ)*p)
    (smallLoss : 8192*(activeSet initial\activeSet current).card≤mu initial) :
    let live := liveFamily paths Route.v Route.w (activeSet current)
    ∃v, bestSeed17 (activeVertices initial) (sourceScore live (routeWeight G initial) Route.v)=some v ∧
      Ternary current v ∧
      (let targets := currentTargets live current v
       let c := chooseColor G current v targets
       (∀f,SmallDiameterColoring.Valid G.graph (sem current) f ↔
         SmallDiameterColoring.Valid G.graph (sem (shortChild G current v c)) f ∨
         SmallDiameterColoring.Valid G.graph (sem (child G current v c)) f) ∧
       mu (shortChild G current v c)+1≤mu current ∧
       (reject (child G current v c)=false →
         q≤6144*(mu current-mu (child G current v c)))) := by
  let m : ℚ := mu initial
  let a : ℚ := m^2*p/32
  have mpos : 0<m := by dsimp [m]; exact_mod_cast hm
  have apos : 0<a := by dsimp [a]; positivity
  have loss : (8192:ℚ)*((activeSet initial\activeSet current).card:ℚ)≤m := by
    dsimp [m]
    exact_mod_cast smallLoss
  have lossPaid := mul_le_mul_of_nonneg_right loss (show (0:ℚ)≤m*p by positivity)
  have budget : ((activeSet initial\activeSet current).card:ℚ)*(64*m*p)≤a/2 := by
    dsimp [a]
    nlinarith [lossPaid,show (0:ℚ)≤m^2*p by positivity]
  obtain ⟨v,choice,full,cover,short,long⟩ := surviving_phase_progress G initial current seeds guess
    restrict hs hr hm paths subset marked a (64*m*p) apos initialMass cap budget
  refine ⟨v,choice,full,cover,short,?_⟩
  intro survives
  have progress := long survives
  let delta := mu current-mu (child G current v
    (chooseColor G current v (currentTargets (liveFamily paths Route.v Route.w (activeSet current)) current v)))
  change a≤12*m*(delta:ℚ) at progress
  have cancel : m*(m*p)≤m*(384*(delta:ℚ)) := by dsimp [a] at progress; nlinarith
  have gain := (mul_le_mul_left mpos).mp cancel
  have qbound : (q:ℚ)≤6144*(delta:ℚ) := by change (q:ℚ)≤16*m*p at margin; linarith
  exact_mod_cast qbound

end SmallDiameterColoring.D3C65.Macro
