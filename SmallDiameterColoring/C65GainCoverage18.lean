import SmallDiameterColoring.C65GainCertified18
import SmallDiameterColoring.DeterministicCandidates

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 Survival Persistence
open SmallDiameterColoring.C65.Geometry17

theorem Certified18.root_invariant {n : Nat} {initial : Instance n}
    {seeds : List (Fin n)} {guess : Coloring n} {paths : Finset (Route n)} {q : Nat}
    {t : PhaseTree18 n} (cert : Certified18 initial seeds guess paths q t) :
    Invariant18 initial seeds guess t.state := by
  cases cert with
  | rejected s inv hr => exact inv
  | exit s inv hr he => exact inv
  | step s v c l r inv hr he sel full le re short long lc rc => exact inv

theorem Certified18.coverage {n : Nat} {initial : Instance n}
    {seeds : List (Fin n)} {guess : Coloring n} {paths : Finset (Route n)} {q : Nat}
    {t : PhaseTree18 n} (cert : Certified18 initial seeds guess paths q t) (f : Coloring n) :
    Models t.state f ↔ ∃s∈t.exits, Models s f := by
  induction cert with
  | rejected s inv hr =>
    have impossible : ¬Models s f := fun h => rejected_sound s hr ⟨f,h⟩
    simpa only [PhaseTree18.state,PhaseTree18.exits,List.not_mem_nil,false_and,exists_false] using
      (iff_false_intro impossible)
  | exit s inv hr he => simp only [PhaseTree18.state,PhaseTree18.exits,List.mem_singleton,exists_eq_left]
  | step s v c l r inv hr he sel full le re short long lc rc ihl ihr =>
    change Models s f ↔ ∃u∈l.exits++r.exits,Models u f
    rw [(show Models s f ↔ Models (shortChild s v c) f ∨ Models (child s v c) f from (child_shortChild_cover s v c f).trans or_comm),←le,←re,ihl,ihr]
    simp only [List.mem_append,or_and_right,exists_or]

theorem Certified18.exit_spec {n : Nat} {initial : Instance n}
    {seeds : List (Fin n)} {guess : Coloring n} {paths : Finset (Route n)} {q : Nat}
    {t : PhaseTree18 n} (cert : Certified18 initial seeds guess paths q t) :
    ∀s∈t.exits, Invariant18 initial seeds guess s ∧ Gain.rejected s=false ∧
      (ternarySet initial).card <8192*lost18 initial s := by
  induction cert with
  | rejected s inv hr => intro u hu; cases hu
  | exit s inv hr he =>
    intro u hu
    have eq : u=s := List.mem_singleton.mp hu
    subst u
    exact ⟨inv,hr,of_decide_eq_true he⟩
  | step s v c l r inv hr he sel full le re short long lc rc ihl ihr =>
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact ihl u h
    · exact ihr u h

theorem pin_invariant18 {n : Nat} (initial : Instance n)
    (seeds : List (Fin n)) (guess : Coloring n) :
    Invariant18 initial seeds guess (sampleChild initial seeds guess) :=
  ⟨(close_spec _).2.2.1,(close_spec _).2.2.2.1,(close_spec _).1⟩

/-- A complete deterministic macro-phase for a single actual seed assignment. -/
def phase18 {n : Nat} (initial : Instance n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) (guess : Coloring n) : PhaseTree18 n :=
  grow18 initial paths ((ternarySet initial).card+1) (sampleChild initial seeds guess)

theorem phase_certified18 {n : Nat} (initial : Instance n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) (rho : ℚ) (q : Nat)
    (ready : Ready18 initial seeds paths rho q) (guess : Coloring n) :
    Certified18 initial seeds guess paths q (phase18 initial seeds paths guess) := by
  apply grow_certified18 initial seeds guess paths rho q ready _ _ (pin_invariant18 initial seeds guess)
  intro _
  have bound := measure_mono18 initial (sampleChild initial seeds guess)
    (fun u => ((close_spec _).2.2.1 u).trans (restrict_dom_subset initial _ u))
  omega

/-- Only assignments on the physical sample are generated. Rejected attempts remain in the forest. -/
def forest18 {n : Nat} (initial : Instance n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) : List (PhaseTree18 n) :=
  (Sampling.colorings seeds).map (phase18 initial seeds paths)

theorem forest_length18 {n : Nat} (initial : Instance n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) :
    (forest18 initial seeds paths).length=3^seeds.length := by
  simp only [forest18,List.length_map,Sampling.colorings_length]

theorem forest_coverage18 {n : Nat} (initial : Instance n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) (rho : ℚ) (q : Nat)
    (ready : Ready18 initial seeds paths rho q) (f : Coloring n) :
    Models initial f ↔
      ∃t∈forest18 initial seeds paths, ∃s∈t.exits,Models s f := by
  constructor
  · intro valid
    obtain ⟨guess,hg,agree⟩ := Sampling.colorings_complete seeds f
    have pinned := (sampleChild_models initial seeds guess f).mpr ⟨valid,fun v hv => (agree v hv).symm⟩
    have cert := phase_certified18 initial seeds paths rho q ready guess
    have root : (phase18 initial seeds paths guess).state=sampleChild initial seeds guess :=
      grow_state18 initial paths _ _
    refine ⟨phase18 initial seeds paths guess,List.mem_map.mpr ⟨guess,hg,rfl⟩,?_⟩
    exact (cert.coverage f).mp (root ▸ pinned)
  · rintro ⟨t,ht,s,hs,valid⟩
    obtain ⟨guess,hg,eq⟩ := List.mem_map.mp ht
    subst t
    have cert := phase_certified18 initial seeds paths rho q ready guess
    have pinned := (cert.coverage f).mpr ⟨s,hs,valid⟩
    have root := grow_state18 initial paths ((ternarySet initial).card+1) (sampleChild initial seeds guess)
    change Models (grow18 initial paths ((ternarySet initial).card+1) (sampleChild initial seeds guess)).state f at pinned
    rw [root] at pinned
    exact ((sampleChild_models initial seeds guess f).mp pinned).1


end SmallDiameterColoring.D3C65.Gain.Phase18
