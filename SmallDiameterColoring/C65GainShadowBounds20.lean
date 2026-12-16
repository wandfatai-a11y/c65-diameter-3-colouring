import SmallDiameterColoring.C65GainShadowRAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec Physical19
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem shadow_edges_canonical20 {n : Nat} (s : Flat19 n) :
    shadowEdges20 s=(allPairs n).filter (fun uv => strongAdjacency20 s uv.1 uv.2) := by
  have fin3 : List.finRange 3=[0,1,2] := by decide
  have emptyRows (vs : List (Fin n)) : vs.flatMap (fun _ => ([] : List (Fin n×Fin n)))=[] := by
    induction vs <;> simp_all
  have row (u : Fin n) (vs : List (Fin n)) :
      vs.flatMap (fun v => if strongAdjacency20 s u v then [(u,v)] else [])=
        (vs.filter (fun v => strongAdjacency20 s u v)).map (Prod.mk u) := by
    induction vs with
    | nil => rfl
    | cons v vs ih => cases h:strongAdjacency20 s u v <;> simp [h,ih]
  have squash (b : Bool) (x : Fin n×Fin n) :
      (match (if b then some x else none) with | none => [] | some y => [y])=
        (if b then [x] else []) := by cases b <;> rfl
  simp [shadowEdges20,shadow_scan_value20,closureMoves,List.product,fin3,shadowHead20,allPairs,
    List.filterMap_flatMap,List.filterMap_map,List.map_flatMap,List.flatMap_assoc,List.flatMap_map,
    List.filter_flatMap,List.filter_map,List.filterMap_cons,emptyRows,Function.comp_def]
  apply congrArg (fun f : Fin n→List (Fin n×Fin n) => (List.finRange n).flatMap f)
  funext u
  rw [←row u (List.finRange n)]
  apply congrArg (fun f : Fin n→List (Fin n×Fin n) => (List.finRange n).flatMap f)
  funext v
  cases h:strongAdjacency20 s u v <;> simp [h]

theorem shadow_edges_nodup20 {n : Nat} (s : Flat19 n) : (shadowGraph20 s).edges.Nodup := by
  change (shadowEdges20 s).Nodup
  rw [shadow_edges_canonical20]
  exact (allPairs_nodup n).filter _

theorem shadow_edges_length20 {n : Nat} (s : Flat19 n) : (shadowGraph20 s).edges.length≤n*n := by
  change (shadowEdges20 s).length≤n*n
  rw [shadow_edges_canonical20]
  exact (List.length_filter_le _ _).trans (allPairs_length n).le

end SmallDiameterColoring.D3C65.Gain.Physical20
