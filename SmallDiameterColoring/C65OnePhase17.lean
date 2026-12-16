import SmallDiameterColoring.C65GoodSample17
import SmallDiameterColoring.C65PhaseInvariant17

namespace SmallDiameterColoring.D3C65
open Exec D3 Sampling C65.Geometry17
open Survival Collective Persistence
open scoped BigOperators
set_option maxHeartbeats 1200000

-- The marking witness is an ACTUAL vertex of the computed sample.
theorem good_family_marked_sample17 {n p : Nat} (G : EGraph n) (initial : State n)
    (hp : 0<p) (j : Nat) (seed : Seed p) (D0 : ℚ) (r : Route n)
    (hr : r∈goodFamily17 G initial hp j seed D0) :
    ∃x∈sample initial p hp (ternaryVertices initial) seed j,G.graph.Adj x r.a := by
  have marked := (good_family_subset17 G initial hp j seed D0 r hr).2
  obtain ⟨x,hx,chosen⟩ := List.any_eq_true.mp marked
  have eligible := (eligible_vertices_member17 G initial r x).mp hx
  refine ⟨x,?_,G.symm eligible.2.2⟩
  apply List.mem_filter.mpr
  refine ⟨?_,chosen⟩
  simp [ternaryVertices,List.mem_ofFn,eligible.2.1]

-- C65 L07--L11 in one statement. The chosen seed precedes every guess and
-- every reachable restricted state; no satisfying colouring is an input.
-- The graph, routes, orientation and weights remain frozen throughout.
theorem sampled_phase_progress17 {n p : Nat} (G : EGraph n) (initial : State n)
    (hp : PrimeModulus p) (hb : mu initial≤p) (hm : 0<mu initial)
    (j : Nat) (hjpos : 0<j) (hj : j≤p) (E D R : Nat)
    (quietE : ∀v z,Ternary initial v → Ternary initial z → v≠z → b4Count G initial v z<E)
    (quietD : ∀z,Ternary initial z → degreeU G initial z≤D) (eR : E≤R) (dR : D≤R)
    (loadScale : (R:ℚ)≤(mu initial:ℚ)*((j:ℚ)/p))
    (abundance : (mu initial:ℚ)^2≤4*((selectedPaths G initial).toFinset.card:ℚ))
    (sparse : ∀r∈selectedPaths G initial,j*(degreeU G initial r.a-1)≤p)
    (q : Nat) (margin : (q:ℚ)≤16*(mu initial:ℚ)*((j:ℚ)/p)) :
    ∃seed,chooseGoodSeed17 G initial (by have:=hp.1; omega) j=some seed ∧ seed∈bijectiveSeeds p ∧
      (sample initial p (by have:=hp.1; omega) (ternaryVertices initial) seed j).length≤j ∧
      let seeds := sample initial p (by have:=hp.1; omega) (ternaryVertices initial) seed j
      let paths := goodFamily17 G initial (by have:=hp.1; omega) j seed
        (64*(mu initial:ℚ)*((j:ℚ)/p))
      ∀(guess : Coloring n) (current : State n),
        Restricts (sem current) (sem (pin initial seeds guess)) →
        Saturated G current → reject current=false →
        8192*(activeSet initial\activeSet current).card≤mu initial →
        let live := liveFamily paths Route.v Route.w (activeSet current)
        ∃v,bestSeed17 (activeVertices initial) (sourceScore live (routeWeight G initial) Route.v)=some v ∧
          Ternary current v ∧
          (let targets := currentTargets live current v
           let c := chooseColor G current v targets
           (∀f,SmallDiameterColoring.Valid G.graph (sem current) f ↔
             SmallDiameterColoring.Valid G.graph (sem (shortChild G current v c)) f ∨
             SmallDiameterColoring.Valid G.graph (sem (child G current v c)) f) ∧
           mu (shortChild G current v c)+1≤mu current ∧
           (reject (child G current v c)=false →
             q≤6144*(mu current-mu (child G current v c)))) := by
  obtain ⟨seed,chosen,member,mass,cap,size⟩ := concrete_good_sample17 G initial hp hb hm j hjpos hj E D R
    quietE quietD eR dR loadScale abundance sparse
  refine ⟨seed,chosen,member,size,?_⟩
  dsimp only
  intro guess current restrict saturated accepted lost
  apply Macro.concrete_phase_progress G initial current
    (sample initial p (by have:=hp.1; omega) (ternaryVertices initial) seed j) guess
    restrict saturated accepted hm
    (goodFamily17 G initial (by have:=hp.1; omega) j seed (64*(mu initial:ℚ)*((j:ℚ)/p)))
    (fun r hr => (good_family_subset17 G initial (by have:=hp.1; omega) j seed _ r hr).1)
    (fun r hr => good_family_marked_sample17 G initial (by have:=hp.1; omega) j seed _ r hr)
    ((j:ℚ)/p) (div_pos (by exact_mod_cast hjpos) (by exact_mod_cast (show 0<p by have:=hp.1; omega)))
    q margin mass cap lost

end SmallDiameterColoring.D3C65
