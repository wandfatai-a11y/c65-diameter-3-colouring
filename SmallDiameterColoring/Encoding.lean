import SmallDiameterColoring.Executable

namespace SmallDiameterColoring
namespace Exec

def encodePred {n : Nat} (L : Lists n) [∀ v c, Decidable (L v c)] : State n :=
  encode fun v c => decide (L v c)

theorem encodePred_iff {n : Nat} (L : Lists n) [∀ v c, Decidable (L v c)]
    (v : Fin n) (c : Color) : sem (encodePred L) v c ↔ L v c := by
  simp [encodePred, encode_sem]

theorem encodePred_valid {n : Nat} (g : Graph n) (L : Lists n)
    [∀ v c, Decidable (L v c)] (f : Coloring n) :
    Valid g (sem (encodePred L)) f ↔ Valid g L f := by
  constructor
  · intro h
    exact ⟨fun v => (encodePred_iff L v (f v)).mp (h.1 v),h.2⟩
  · intro h
    exact ⟨fun v => (encodePred_iff L v (f v)).mpr (h.1 v),h.2⟩

def edgeAtoms (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u,v)

theorem mem_edgeAtoms {n : Nat} (u v : Fin n) : (u,v) ∈ edgeAtoms n := by
  exact List.mem_flatMap.mpr ⟨u,List.mem_ofFn.mpr ⟨u,rfl⟩,
    List.mem_map.mpr ⟨v,List.mem_ofFn.mpr ⟨v,rfl⟩,rfl⟩⟩

theorem edgeAtoms_length (n : Nat) : (edgeAtoms n).length = n*n := by
  unfold edgeAtoms
  rw [length_flatMap_const _ _ n (by intro u hu; simp)]
  simp

def encodeGraph {n : Nat} (g : Graph n) [∀ u v, Decidable (g.Adj u v)] : EGraph n where
  edges := (edgeAtoms n).filter fun p => decide (g.Adj p.1 p.2)
  symm := by
    intro u v h
    simp only [List.mem_filter, decide_eq_true_eq] at h ⊢
    exact ⟨mem_edgeAtoms v u,g.symm h.2⟩
  irrefl := by
    intro u h
    simp only [List.mem_filter, decide_eq_true_eq] at h
    exact g.irrefl u h.2

theorem encodeGraph_adj {n : Nat} (g : Graph n) [∀ u v, Decidable (g.Adj u v)]
    (u v : Fin n) : (encodeGraph g).graph.Adj u v ↔ g.Adj u v := by
  simp [EGraph.graph, encodeGraph, mem_edgeAtoms]

theorem encodeGraph_length {n : Nat} (g : Graph n) [∀ u v, Decidable (g.Adj u v)] :
    (encodeGraph g).edges.length ≤ n*n := by
  calc
    _ ≤ (edgeAtoms n).length := List.length_filter_le _ _
    _ = n*n := edgeAtoms_length n

theorem encode_instance_valid {n : Nat} (g : Graph n) (L : Lists n)
    [∀ u v, Decidable (g.Adj u v)] [∀ v c, Decidable (L v c)] (f : Coloring n) :
    Valid (encodeGraph g).graph (sem (encodePred L)) f ↔ Valid g L f := by
  constructor
  · intro h
    refine ⟨fun v => (encodePred_iff L v (f v)).mp (h.1 v), ?_⟩
    intro u v huv
    exact h.2 u v ((encodeGraph_adj g u v).mpr huv)
  · intro h
    refine ⟨fun v => (encodePred_iff L v (f v)).mpr (h.1 v), ?_⟩
    intro u v huv
    exact h.2 u v ((encodeGraph_adj g u v).mp huv)

end Exec
end SmallDiameterColoring
