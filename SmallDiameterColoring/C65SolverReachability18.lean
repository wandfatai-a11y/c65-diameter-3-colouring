import SmallDiameterColoring.C65SolverExpansion18

namespace SmallDiameterColoring.D3C65.Solver18
open Exec D3 Sampling Preliminary18 Parameters18 Controller18

theorem preliminary_vertices18 (p : Problem18) (r : Choice18 p.vertices)
    (b : Branch18 p) (hb : b∈preliminaryBranches18 p r) : b.child.vertices≤p.vertices := by
  rcases List.mem_append.mp hb with ordinary|equality
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ordinary
    exact le_refl _
  · cases r with
    | b1 v => simp at equality
    | b2 v => simp at equality
    | b3 v => simp at equality
    | b4 v z =>
      obtain ⟨hm,_⟩ := List.mem_filter.mp equality
      have trial : equalityTrial18 p v z=some b := by
        simpa only [Option.mem_toList,Option.mem_iff] using hm
      have shape := equality_trial_shape18 p v z b trial
      omega

theorem expansion_vertices18 (p : Problem18) (bs : List (Branch18 p))
    (computed : expansion18 p=some bs) (b : Branch18 p) (member : b∈bs) :
    b.child.vertices≤p.vertices := by
  unfold expansion18 at computed
  split at computed
  · cases selected : Preliminary18.select18 p.graph p.state with
    | some r =>
      simp only [selected,Option.some.injEq] at computed
      cases computed
      exact preliminary_vertices18 p r b member
    | none =>
      simp only [selected] at computed
      cases forest : ordinaryForest18 p.graph p.state with
      | none => simp [forest] at computed
      | some trees =>
        simp only [forest,Option.map_some,Option.some.injEq] at computed
        cases computed
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp member
        exact le_refl _
  · simp at computed

/-- Reachability includes every candidate call; early success can only remove calls. -/
inductive Reachable18 (initial : Problem18) : Nat → Problem18 → Prop where
  | root : Reachable18 initial (initial.measure+1) initial
  | child (k : Nat) (p : Problem18) (bs : List (Branch18 p)) (b : Branch18 p) :
      Reachable18 initial (k+1) p → reject p.state=false →
      expansion18 p=some bs → b∈bs → Reachable18 initial k b.child

theorem reachable_invariants18 {initial : Problem18} (hp : Admissible18 initial)
    {fuel : Nat} {p : Problem18} (reachable : Reachable18 initial fuel p) :
    Admissible18 p ∧ p.measure<fuel ∧ p.vertices≤ initial.vertices := by
  induction reachable with
  | root => exact ⟨hp,by omega,le_refl _⟩
  | child k p bs b prev hr computed member ih =>
    have contract := expansion_certified18 p ih.1 bs computed
    have descent := contract.descent b member
    exact ⟨contract.admissible b member,by omega,
      (expansion_vertices18 p bs computed b member).trans ih.2.2⟩

theorem zero_fallback_unreachable18 {initial : Problem18} (hp : Admissible18 initial) (p : Problem18) :
    ¬Reachable18 initial 0 p := by
  intro reachable
  have bound := (reachable_invariants18 hp reachable).2.1
  omega

theorem reachable_terminal_small18 {initial : Problem18} (hp : Admissible18 initial)
    {fuel : Nat} {p : Problem18} (reachable : Reachable18 initial fuel p)
    (terminal : expansion18 p=none) : largeCheck18 p.measure=false := by
  apply Bool.eq_false_iff.mpr
  intro large
  obtain ⟨bs,computed⟩ := large_expands18 p (reachable_invariants18 hp reachable).1 large
  rw [terminal] at computed
  contradiction

end SmallDiameterColoring.D3C65.Solver18
