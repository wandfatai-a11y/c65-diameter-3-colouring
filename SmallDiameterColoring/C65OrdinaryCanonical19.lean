import SmallDiameterColoring.C65OrdinaryPropagation19

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec D3 Sampling Parameters18 Preliminary18 Controller18 FiniteQuotient18

-- Exactly the size invariants required by the existing checked RAM procedures.
-- This format does not require a unique ordering or deduplication of the lists.
def Canonical19 (p : Solver18.Problem18) : Prop :=
  p.state.length≤3*p.vertices ∧ p.graph.edges.length≤p.vertices*p.vertices

structure CanonicalInput19 where
  problem : Solver18.Problem18
  canonical : Canonical19 problem

instance (p : Solver18.Problem18) : Decidable (Canonical19 p) := by unfold Canonical19; infer_instance

def canonicalCheck19 (p : Solver18.Problem18) : Bool := decide (Canonical19 p)

theorem canonical_check_correct19 (p : Solver18.Problem18) : canonicalCheck19 p=true ↔ Canonical19 p := by simp [canonicalCheck19]

def normalizedProblem19 (p : Solver18.Problem18) : Solver18.Problem18 :=
  ⟨p.vertices,p.graph,saturate p.graph p.state⟩

theorem normalized_canonical19 (p : Solver18.Problem18) (canonical : Canonical19 p) :
    Canonical19 (normalizedProblem19 p) :=
  ⟨(saturate_spec p.graph p.state).2.2.1.trans canonical.1,canonical.2⟩

theorem equality_trial_canonical19 (p : Solver18.Problem18) (v z : Fin p.vertices)
    (b : Solver18.Branch18 p) (trial : Solver18.equalityTrial18 p v z=some b) : Canonical19 b.child := by
  cases p with
  | mk n G s =>
    cases n with
    | zero => exact v.elim0
    | succ k =>
      dsimp [Solver18.equalityTrial18] at trial
      split at trial <;> try contradiction
      rename_i hne
      split at trial <;> try contradiction
      cases trial
      exact ⟨(saturate_spec (quotientGraph18 G v z hne) _).2.2.1.trans (encode_length _),
        Solver18.quotient_edges_length18 G v z hne⟩

theorem preliminary_canonical19 (p : Solver18.Problem18) (canonical : Canonical19 p)
    (r : Choice18 p.vertices) (b : Solver18.Branch18 p) (member : b∈Solver18.preliminaryBranches18 p r) :
    Canonical19 b.child := by
  rcases List.mem_append.mp member with ordinary|equality
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ordinary
    exact ⟨(Solver18.straight_length18 p.graph p.state r s hs).trans canonical.1,canonical.2⟩
  · cases r with
    | b1 v => simp at equality
    | b2 v => simp at equality
    | b3 v => simp at equality
    | b4 v z =>
      have trial : Solver18.equalityTrial18 p v z=some b := by
        simpa only [Option.mem_toList,Option.mem_iff] using (List.mem_filter.mp equality).1
      exact equality_trial_canonical19 p v z b trial

theorem expansion_canonical19 (p : Solver18.Problem18) (hp : Solver18.Admissible18 p)
    (canonical : Canonical19 p) (bs : List (Solver18.Branch18 p))
    (computed : Solver18.expansion18 p=some bs) (b : Solver18.Branch18 p) (member : b∈bs) : Canonical19 b.child := by
  unfold Solver18.expansion18 at computed
  split at computed
  · rename_i large
    cases selected : Preliminary18.select18 p.graph p.state with
    | some r =>
      simp only [selected,Option.some.injEq] at computed
      cases computed
      exact preliminary_canonical19 p canonical r b member
    | none =>
      obtain ⟨seeds,paths,trees,_,_,result,description,_⟩ := ordinary_phase_concrete18
        p.graph p.state hp.2.1 hp.2.2 hp.1 large ((select_none_iff18 p.graph p.state).mp selected)
      simp only [selected,result,Option.map_some,Option.some.injEq] at computed
      cases computed
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp member
      obtain ⟨t,ht,hst⟩ := List.mem_flatMap.mp hs
      rw [description] at ht
      exact ⟨(Solver18.forest_exit_length18 p.graph p.state seeds paths t ht s hst).trans canonical.1,canonical.2⟩
  · simp at computed

theorem reachable_canonical19 {initial : Solver18.Problem18} (hp : Solver18.Admissible18 initial)
    (canonical : Canonical19 initial) {fuel : Nat} {p : Solver18.Problem18}
    (reachable : Solver18.Reachable18 initial fuel p) : Canonical19 p := by
  induction reachable with
  | root => exact canonical
  | child k p bs b previous hr computed member ih =>
    exact expansion_canonical19 p (Solver18.reachable_invariants18 hp previous).1 ih bs computed b member

end SmallDiameterColoring.D3C65.Ordinary19
