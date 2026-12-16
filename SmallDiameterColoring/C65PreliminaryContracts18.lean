import SmallDiameterColoring.C65Preliminary18

namespace SmallDiameterColoring.D3C65.Preliminary18
open Exec D3 Parameters18

-- All fixed-size children, including every surviving B4 inequality trial.
-- The B4 equality child is represented separately below; it is never silently discarded.
def straightChildren18 {n : Nat} (G : EGraph n) (s : State n) : Choice18 n → List (State n)
  | .b1 v => (b1Children G s v).map Prod.snd
  | .b2 v => b2Children G s v
  | .b3 v => b3Children G G s v
  | .b4 v z => ((distinctColorPairs.map (fun p => twoChild G s v z p.1 p.2))).filter (fun t => !reject t)

def EqualityBranch18 {n : Nat} (G : EGraph n) (s : State n) (r : Choice18 n) (f : Coloring n) : Prop :=
  match r with
  | .b4 v z => ∃hne : v≠z, ¬G.graph.Adj v z ∧ ∃g : Kept z → Color,
      QValid (QuotientGraph (simpleOf G) (collapse v z hne))
        (QuotientLists (collapse v z hne) (sem s)) g ∧ ∀u,g (collapse v z hne u)=f u
  | _ => False

theorem straight_b4_cover18 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n) (f : Coloring n) :
    (∃t∈straightChildren18 G s (.b4 v z), Valid G.graph (sem t) f) ↔
    ∃p∈distinctColorPairs,Valid G.graph (sem (twoChild G s v z p.1 p.2)) f := by
  constructor
  · rintro ⟨t,ht,hf⟩
    obtain ⟨hm,_⟩ := List.mem_filter.mp ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact ⟨p,hp,hf⟩
  · rintro ⟨p,hp,hf⟩
    refine ⟨twoChild G s v z p.1 p.2,?_,hf⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨p,hp,rfl⟩,by simp [valid_not_reject G _ f hf]⟩

theorem preliminary_cover18 {n : Nat} (G : EGraph n) (s : State n) (r : Choice18 n)
    (eligible : Eligible18 G s r) (f : Coloring n) :
    Valid G.graph (sem s) f ↔
      (∃t∈straightChildren18 G s r, Valid G.graph (sem t) f) ∨ EqualityBranch18 G s r f := by
  cases r with
  | b1 v =>
    simp only [EqualityBranch18,or_false,straightChildren18,List.mem_map]
    constructor
    · intro hf
      obtain ⟨c,t,ht,hf⟩ := (b1_enumerated_coverage G s v f).mp hf
      exact ⟨t,⟨(c,t),ht,rfl⟩,hf⟩
    · rintro ⟨t,⟨⟨c,u⟩,hu,hut⟩,hf⟩
      cases hut
      exact (b1_enumerated_coverage G s v f).mpr ⟨c,u,hu,hf⟩
  | b2 v => simpa only [EqualityBranch18,or_false,straightChildren18] using b2_children_cover G s v f
  | b3 v => simpa only [EqualityBranch18,or_false,straightChildren18] using b3_children_cover G G s v f
  | b4 v z =>
    have hne : v≠z := eligible.2.2.1
    rw [straight_b4_cover18]
    constructor
    · intro hf
      rcases (b4_full_solution_cover G s v z hne f).mp hf with hi | he
      · exact Or.inl hi
      · exact Or.inr ⟨hne,he⟩
    · rintro (hi | ⟨_,he⟩)
      · exact (b4_full_solution_cover G s v z hne f).mpr (Or.inl hi)
      · exact (b4_full_solution_cover G s v z hne f).mpr (Or.inr he)

def ChildProgress18 {n : Nat} (G : EGraph n) (s t : State n) : Choice18 n → Prop
  | .b1 _ => mu t+delta18 (mu s)≤mu s
  | .b2 _ => mu t+1≤mu s ∨ mu t+ceilThird (longThreshold18 (mu s))≤mu s
  | .b3 _ => mu t+1≤mu s ∨ mu t+ceilThird (longThreshold18 (mu s))≤mu s
  | .b4 v z => mu t+(if G.graph.Adj v z then delta18 (mu s) else longThreshold18 (mu s))≤mu s

theorem preliminary_straight_progress18 {n : Nat} (G : EGraph n) (s : State n) (r : Choice18 n)
    (eligible : Eligible18 G s r) (t : State n) (member : t∈straightChildren18 G s r) :
    Restricts (sem t) (sem s) ∧ ChildProgress18 G s t r := by
  cases r with
  | b1 v =>
    obtain ⟨⟨c,u⟩,hu,hut⟩ := List.mem_map.mp member
    cases hut
    exact b1_enumerated_progress G s v _ eligible c u hu
  | b2 v =>
    have h := b2_children_progress G s v _ eligible.1 eligible.2 t member
    exact ⟨h.1,h.2.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩
  | b3 v =>
    have h := b3_children_progress G G (fun _ _ h => h) s v _ eligible.1 eligible.2 t member
    exact ⟨h.1,h.2.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩
  | b4 v z =>
    obtain ⟨hm,hr⟩ := List.mem_filter.mp member
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have hf : reject (twoChild G s v z p.1 p.2)=false := by simpa using hr
    exact ⟨twoChild_restricts G s v z p.1 p.2,
      b4_surviving_long_threshold G G (fun _ _ h => h) s v z p.1 p.2
        ((mem_distinctColorPairs _ _).mp hp) _ eligible.2.2.2 hf⟩

theorem equality_measure_drop18 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n)
    (eligible : Eligible18 G s (.b4 v z)) :
    collapsedMeasure s v z eligible.2.2.1+1≤mu s :=
  collapse_measure_loss s v z eligible.2.2.1 eligible.2.1


theorem straight_children_length18 {n : Nat} (G : EGraph n) (s : State n) (r : Choice18 n) :
    (straightChildren18 G s r).length≤6 := by
  cases r with
  | b1 v =>
    simp only [straightChildren18,List.length_map]
    unfold b1Children
    exact (List.length_filterMap_le _ _).trans (by simp)
  | b2 v =>
    unfold straightChildren18 b2Children
    exact (List.length_filter_le _ _).trans (by simp)
  | b3 v =>
    unfold straightChildren18 b3Children
    exact (List.length_filter_le _ _).trans (by simp)
  | b4 v z =>
    unfold straightChildren18
    exact (List.length_filter_le _ _).trans (by simp [distinctColorPairs_length])

theorem straight_children_closed18 {n : Nat} (G : EGraph n) (s : State n) (r : Choice18 n)
    (t : State n) (member : t∈straightChildren18 G s r) : Saturated G t ∧ reject t=false := by
  cases r with
  | b1 v =>
    obtain ⟨⟨c,u⟩,hu,hut⟩ := List.mem_map.mp member
    cases hut
    obtain ⟨_,hr,rfl⟩ := (mem_b1Children G s v c u).mp hu
    exact ⟨(saturate_spec G _).1,hr⟩
  | b2 v =>
    obtain ⟨hm,hr⟩ := List.mem_filter.mp member
    have hf : reject t=false := by simpa using hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl <;> exact ⟨(saturate_spec G _).1,hf⟩
  | b3 v =>
    obtain ⟨hm,hr⟩ := List.mem_filter.mp member
    have hf : reject t=false := by simpa using hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl <;> exact ⟨(saturate_spec G _).1,hf⟩
  | b4 v z =>
    obtain ⟨hm,hr⟩ := List.mem_filter.mp member
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact ⟨(saturate_spec G _).1,by simpa using hr⟩

end SmallDiameterColoring.D3C65.Preliminary18
