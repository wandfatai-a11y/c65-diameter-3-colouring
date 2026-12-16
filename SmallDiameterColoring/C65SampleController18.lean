import SmallDiameterColoring.C65PhaseCoverage18

namespace SmallDiameterColoring.D3C65.Controller18
open Exec D3 Sampling Survival
open SmallDiameterColoring.C65.Geometry17
open scoped BigOperators

def sampleForest18 {n p : Nat} (G : EGraph n) (initial : State n) (hp : 0<p) (j : Nat) :
    Option (List (PhaseTree18 n)) :=
  (chooseGoodSeed17 G initial hp j).map fun seed =>
    forest18 G initial (sample initial p hp (ternaryVertices initial) seed j)
      (goodFamily17 G initial hp j seed (64*(mu initial:ℚ)*((j:ℚ)/p)))

/-- Instantiation of the controller certificate by the computed affine seed and actual trimmed routes. -/
theorem concrete_controller_ready18 {n p : Nat} (G : EGraph n) (initial : State n)
    (hp : PrimeModulus p) (hb : mu initial≤p) (hm : 0<mu initial)
    (j : Nat) (hjpos : 0<j) (hj : j≤p) (E D R : Nat)
    (quietE : ∀v z,Ternary initial v → Ternary initial z → v≠z → b4Count G initial v z<E)
    (quietD : ∀z,Ternary initial z → degreeU G initial z≤D) (eR : E≤R) (dR : D≤R)
    (loadScale : (R:ℚ)≤(mu initial:ℚ)*((j:ℚ)/p))
    (abundance : (mu initial:ℚ)^2≤4*((selectedPaths G initial).toFinset.card:ℚ))
    (sparse : ∀r∈selectedPaths G initial,j*(degreeU G initial r.a-1)≤p)
    (q : Nat) (hq : 0<q) (margin : (q:ℚ)≤16*(mu initial:ℚ)*((j:ℚ)/p)) :
    ∃seed, chooseGoodSeed17 G initial (by have:=hp.1; omega) j=some seed ∧
      seed∈bijectiveSeeds p ∧
      (sample initial p (by have:=hp.1; omega) (ternaryVertices initial) seed j).length≤j ∧
      Ready18 G initial (sample initial p (by have:=hp.1; omega) (ternaryVertices initial) seed j)
        (goodFamily17 G initial (by have:=hp.1; omega) j seed (64*(mu initial:ℚ)*((j:ℚ)/p)))
        ((j:ℚ)/p) q := by
  obtain ⟨seed,chosen,member,mass,cap,size⟩ := concrete_good_sample17 G initial hp hb hm j hjpos hj
    E D R quietE quietD eR dR loadScale abundance sparse
  refine ⟨seed,chosen,member,size,?_⟩
  refine ⟨hm,div_pos (by exact_mod_cast hjpos) (by exact_mod_cast (show 0<p by have:=hp.1; omega)),
    hq,?_,?_,margin,mass,cap⟩
  · intro r hr
    exact (good_family_subset17 G initial _ j seed _ r hr).1
  · intro r hr
    exact good_family_marked_sample17 G initial _ j seed _ r hr

theorem phase_root_measure18 {n : Nat} (G : EGraph n) (initial : State n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) (guess : Coloring n) :
    mu (phase18 G initial seeds paths guess).state≤mu initial := by
  change mu (grow18 G initial paths (mu initial+1) (pinChild G initial seeds guess)).state≤mu initial
  rw [grow_state18]
  exact D2.mu_mono initial _ (pinChild_restricts G initial seeds guess)

theorem forest_certified18 {n : Nat} (G : EGraph n) (initial : State n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) (rho : ℚ) (q : Nat)
    (ready : Ready18 G initial seeds paths rho q) :
    ∀t∈forest18 G initial seeds paths,
      (∃guess∈colorings seeds, Certified18 G initial seeds guess paths q t) ∧ mu t.state≤mu initial := by
  intro t ht
  obtain ⟨guess,hg,eq⟩ := List.mem_map.mp ht
  subst t
  exact ⟨⟨guess,hg,phase_certified18 G initial seeds paths rho q ready guess⟩,
    phase_root_measure18 G initial seeds paths guess⟩

end SmallDiameterColoring.D3C65.Controller18
