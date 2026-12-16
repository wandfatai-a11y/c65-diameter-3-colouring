import SmallDiameterColoring.C65SolverReachability18
import SmallDiameterColoring.C65SolverCorrectness18

namespace SmallDiameterColoring.D3C65.Solver18
open Exec D3 Sampling Parameters18 Preliminary18 Controller18 FiniteQuotient18

-- Lengths below are physical list lengths, including duplicate atoms/edges.
theorem child_length18 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    (child G s v c).length≤ s.length :=
  (saturate_spec G (assigned s v c)).2.2.1.trans (assigned_length s v c)

theorem short_child_length18 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    (shortChild G s v c).length≤ s.length :=
  (saturate_spec G (excluded s v c)).2.2.1.trans (excluded_length s v c)

theorem two_child_length18 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n) (c d : Color) :
    (twoChild G s v z c d).length≤ s.length :=
  ((saturate_spec G _).2.2.1.trans (assigned_length (assigned s v c) z d)).trans (assigned_length s v c)

theorem pin_child_length18 {n : Nat} (G : EGraph n) (s : State n)
    (seeds : List (Fin n)) (guess : Coloring n) : (pinChild G s seeds guess).length≤ s.length :=
  (saturate_spec G (pin s seeds guess)).2.2.1.trans (List.length_filter_le _ _)

theorem straight_length18 {n : Nat} (G : EGraph n) (s : State n) (r : Choice18 n)
    (t : State n) (member : t∈straightChildren18 G s r) : t.length≤ s.length := by
  cases r with
  | b1 v =>
    obtain ⟨⟨c,u⟩,hu,hut⟩ := List.mem_map.mp member
    cases hut
    obtain ⟨_,_,rfl⟩ := (mem_b1Children G s v c u).mp hu
    exact child_length18 G s v c
  | b2 v =>
    have hm := (List.mem_filter.mp member).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact short_child_length18 G s v _
    · exact child_length18 G s v _
  | b3 v =>
    have hm := (List.mem_filter.mp member).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact short_child_length18 G s v _
    · exact child_length18 G s v _
  | b4 v z =>
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
    exact two_child_length18 G s v z p.1 p.2

theorem grow_exit_length18 {n : Nat} (G : EGraph n) (initial : State n)
    (paths : Finset (C65.Geometry17.Route n)) (fuel : Nat) (current : State n)
    (t : State n) (member : t∈(grow18 G initial paths fuel current).exits) : t.length≤ current.length := by
  induction fuel generalizing current with
  | zero =>
    unfold grow18 at member
    split at member
    · simp [PhaseTree18.exits] at member
    · split at member
      · have eq : t=current := List.mem_singleton.mp member
        exact eq ▸ le_refl current.length
      · have eq : t=current := List.mem_singleton.mp member
        exact eq ▸ le_refl current.length
  | succ k ih =>
    unfold grow18 at member
    split at member
    · simp [PhaseTree18.exits] at member
    · split at member
      · have eq : t=current := List.mem_singleton.mp member
        exact eq ▸ le_refl current.length
      · cases chosen : Controller18.select18 G initial current paths with
        | none =>
          simp only [chosen,PhaseTree18.exits,List.mem_singleton] at member
          exact member ▸ le_refl current.length
        | some vc =>
          rcases vc with ⟨v,c⟩
          simp only [chosen,PhaseTree18.exits,List.mem_append] at member
          rcases member with hl|hr
          · exact (ih _ hl).trans (short_child_length18 G current v c)
          · exact (ih _ hr).trans (child_length18 G current v c)

theorem forest_exit_length18 {n : Nat} (G : EGraph n) (initial : State n)
    (seeds : List (Fin n)) (paths : Finset (C65.Geometry17.Route n)) (t : PhaseTree18 n)
    (ht : t∈forest18 G initial seeds paths) (s : State n) (hs : s∈t.exits) : s.length≤ initial.length := by
  obtain ⟨guess,_,rfl⟩ := List.mem_map.mp ht
  exact (grow_exit_length18 G initial paths _ _ s hs).trans (pin_child_length18 G initial seeds guess)

theorem quotient_edges_length18 {k : Nat} (G : EGraph (k+1)) (v z : Fin (k+1)) (hne : v≠z) :
    (quotientGraph18 G v z hne).edges.length≤ k*k := by
  let f := fun i : Fin k => ((List.finRange k).filter (fun j => decide (adjacency18 G v z hne i j))).map (fun j => (i,j))
  have bound : ∀xs : List (Fin k),(xs.flatMap f).length≤ xs.length*k := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have first : (f i).length≤ k := by
        dsimp [f]
        simpa only [List.length_map,List.length_finRange] using List.length_filter_le (fun j => decide (adjacency18 G v z hne i j)) (List.finRange k)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  simpa only [quotientGraph18,quotientEdges18,List.length_finRange] using bound (List.finRange k)

theorem equality_trial_lengths18 (p : Problem18) (v z : Fin p.vertices) (b : Branch18 p)
    (hb : equalityTrial18 p v z=some b) :
    b.child.state.length≤3*p.vertices ∧ b.child.graph.edges.length≤ p.vertices*p.vertices := by
  cases p with
  | mk n G s =>
    cases n with
    | zero => exact v.elim0
    | succ k =>
      dsimp [equalityTrial18] at hb
      split at hb <;> try contradiction
      rename_i hne
      split at hb <;> try contradiction
      cases hb
      have state := (saturate_spec (quotientGraph18 G v z hne) (quotientState18 s v z hne)).2.2.1.trans (encode_length _)
      have edges := quotient_edges_length18 G v z hne
      constructor
      · change (saturate (quotientGraph18 G v z hne) _).length≤3*(k+1)
        omega
      · change (quotientGraph18 G v z hne).edges.length≤(k+1)*(k+1)
        nlinarith

theorem preliminary_representation18 (p : Problem18) (r : Choice18 p.vertices) (b : Branch18 p)
    (hb : b∈preliminaryBranches18 p r) :
    b.child.state.length≤ max p.state.length (3*p.vertices) ∧
      b.child.graph.edges.length≤ max p.graph.edges.length (p.vertices*p.vertices) := by
  rcases List.mem_append.mp hb with ordinary|equality
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ordinary
    exact ⟨(straight_length18 p.graph p.state r s hs).trans (le_max_left _ _),le_max_left _ _⟩
  · cases r with
    | b1 v => simp at equality
    | b2 v => simp at equality
    | b3 v => simp at equality
    | b4 v z =>
      have trial : equalityTrial18 p v z=some b := by simpa only [Option.mem_toList,Option.mem_iff] using (List.mem_filter.mp equality).1
      have lengths := equality_trial_lengths18 p v z b trial
      exact ⟨lengths.1.trans (le_max_right _ _),lengths.2.trans (le_max_right _ _)⟩


theorem expansion_representation18 (p : Problem18) (hp : Admissible18 p) (bs : List (Branch18 p))
    (computed : expansion18 p=some bs) (b : Branch18 p) (member : b∈bs) :
    b.child.state.length≤ max p.state.length (3*p.vertices) ∧
      b.child.graph.edges.length≤ max p.graph.edges.length (p.vertices*p.vertices) := by
  unfold expansion18 at computed
  split at computed
  · rename_i large
    cases selected : Preliminary18.select18 p.graph p.state with
    | some r =>
      simp only [selected,Option.some.injEq] at computed
      cases computed
      exact preliminary_representation18 p r b member
    | none =>
      obtain ⟨seeds,paths,trees,_,_,result,description,_⟩ := ordinary_phase_concrete18
        p.graph p.state hp.2.1 hp.2.2 hp.1 large ((select_none_iff18 p.graph p.state).mp selected)
      simp only [selected,result,Option.map_some,Option.some.injEq] at computed
      cases computed
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp member
      obtain ⟨t,ht,hst⟩ := List.mem_flatMap.mp hs
      rw [description] at ht
      exact ⟨(forest_exit_length18 p.graph p.state seeds paths t ht s hst).trans (le_max_left _ _),le_max_left _ _⟩
  · simp at computed

theorem reachable_representation18 {initial : Problem18} (hp : Admissible18 initial)
    {fuel : Nat} {p : Problem18} (reachable : Reachable18 initial fuel p) :
    p.state.length≤ max initial.state.length (3*initial.vertices) ∧
      p.graph.edges.length≤ max initial.graph.edges.length (initial.vertices*initial.vertices) := by
  induction reachable with
  | root => exact ⟨le_max_left _ _,le_max_left _ _⟩
  | child k p bs b previous hr computed member ih =>
    have inv := reachable_invariants18 hp previous
    have localBound := expansion_representation18 p inv.1 bs computed b member
    constructor
    · exact localBound.1.trans (max_le ih.1 ((Nat.mul_le_mul_left 3 inv.2.2).trans (le_max_right _ _)))
    · exact localBound.2.trans (max_le ih.2 ((Nat.mul_le_mul inv.2.2 inv.2.2).trans (le_max_right _ _)))

-- The encoded-input size includes redundant physical atoms and edges.
def inputSize18 (p : Problem18) : Nat := p.vertices+p.graph.edges.length+p.state.length+1

theorem input_size_positive18 (p : Problem18) : 0< inputSize18 p := by unfold inputSize18; omega

theorem reachable_input_size_bounds18 {initial : Problem18} (hp : Admissible18 initial)
    {fuel : Nat} {p : Problem18} (reachable : Reachable18 initial fuel p) :
    p.vertices≤ inputSize18 initial ∧ p.state.length≤3*inputSize18 initial ∧
      p.graph.edges.length≤ inputSize18 initial*inputSize18 initial := by
  have rep := reachable_representation18 hp reachable
  have vertices := (reachable_invariants18 hp reachable).2.2
  have iv : initial.vertices≤ inputSize18 initial := by unfold inputSize18; omega
  have il : initial.state.length≤ inputSize18 initial := by unfold inputSize18; omega
  have ie : initial.graph.edges.length≤ inputSize18 initial := by unfold inputSize18; omega
  have positive := input_size_positive18 initial
  refine ⟨vertices.trans iv,rep.1.trans (max_le ?_ ?_),rep.2.trans (max_le ?_ ?_)⟩
  · omega
  · omega
  · nlinarith
  · exact Nat.mul_le_mul iv iv

theorem reachable_vertex_index_bound18 {initial : Problem18} (hp : Admissible18 initial)
    {fuel : Nat} {p : Problem18} (reachable : Reachable18 initial fuel p) (v : Fin p.vertices) :
    v.val< inputSize18 initial := lt_of_lt_of_le v.isLt (reachable_input_size_bounds18 hp reachable).1

-- This is a physical answer list. No cost bound for arbitrary function queries is asserted.
def materialize18 {n : Nat} (f : Coloring n) : List Color := List.ofFn f

theorem materialize_length18 {n : Nat} (f : Coloring n) : (materialize18 f).length=n := by simp [materialize18]

theorem materialize_get18 {n : Nat} (f : Coloring n) (v : Fin n) :
    (materialize18 f)[v.val]'(by simpa [materialize18] using v.isLt)=f v := by simp [materialize18]

def articleMaterialized18 {n : Nat} (G : EGraph n) (s : State n) : Option (List Color) :=
  (articleSolve18 G s).map materialize18

theorem article_materialized_correct18 {n : Nat} (G : EGraph n) (s : State n)
    (hd : DiameterAtMostThree (simpleOf G)) (answer : List Color)
    (computed : articleMaterialized18 G s=some answer) :
    answer.length=n ∧ ∃f,SmallDiameterColoring.Valid G.graph (sem s) f ∧ answer=materialize18 f := by
  obtain ⟨f,hf,he⟩ := Option.map_eq_some_iff.mp computed
  subst answer
  exact ⟨materialize_length18 f,f,articleSolve_sound18 G s hd f hf,rfl⟩

end SmallDiameterColoring.D3C65.Solver18
