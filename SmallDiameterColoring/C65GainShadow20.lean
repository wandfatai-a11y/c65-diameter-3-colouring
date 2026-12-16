import SmallDiameterColoring.C65GainPreferredRAM20
import SmallDiameterColoring.C65CatalogTransport20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def shadowHead20 {n : Nat} (s : Flat19 n) (m : ClosureMove n) : Bool :=
  decide (m.2.1=0) && decide (m.2.2.2=0) && strongAdjacency20 s m.1 m.2.2.1

def shadowScan20 {n : Nat} (s : Flat19 n) : List (ClosureMove n) → List (Fin n×Fin n)
  | [] => []
  | m::ms => if shadowHead20 s m then (m.1,m.2.2.1)::shadowScan20 s ms else shadowScan20 s ms

def shadowEdges20 {n : Nat} (s : Flat19 n) : List (Fin n×Fin n) := shadowScan20 s (closureMoves n)

theorem shadow_scan_value20 {n : Nat} (s : Flat19 n) (ms : List (ClosureMove n)) :
    shadowScan20 s ms=ms.filterMap (fun m => if shadowHead20 s m then some (m.1,m.2.2.1) else none) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [shadowScan20,List.filterMap_cons,ih];cases shadowHead20 s m <;> rfl

theorem shadow_edges_member20 {n : Nat} (s : Flat19 n) (u v : Fin n) :
    (u,v)∈shadowEdges20 s ↔ (strongShadow (decode19 s)).Adj u v := by
  rw [shadowEdges20,shadow_scan_value20]
  constructor
  · intro member
    obtain ⟨⟨i,a,j,b⟩,_,eq⟩:=List.mem_filterMap.mp member
    split_ifs at eq with tested
    · have same:=Option.some.inj eq
      have hi:=congrArg Prod.fst same
      have hj:=congrArg Prod.snd same
      dsimp only at hi hj
      subst i;subst j
      have works:=tested
      simp only [shadowHead20,Bool.and_eq_true] at works
      have final:=works.2
      rw [strong_adjacency_spec20] at final
      exact of_decide_eq_true final
  · intro edge
    refine List.mem_filterMap.mpr ⟨(u,0,v,0),closureMoves_complete _,?_⟩
    have adj : strongAdjacency20 s u v=true:=by rw [strong_adjacency_spec20];exact decide_eq_true edge
    simp only [shadowHead20,decide_true,Bool.true_and,adj,↓reduceIte]

def shadowGraph20 {n : Nat} (s : Flat19 n) : EGraph n where
  edges:=shadowEdges20 s
  symm:=by intro u v h;apply (shadow_edges_member20 s v u).mpr;exact (strongShadow (decode19 s)).symm ((shadow_edges_member20 s u v).mp h)
  irrefl:=by intro u h;exact (strongShadow (decode19 s)).loopless u ((shadow_edges_member20 s u u).mp h)

theorem shadow_graph_exact20 {n : Nat} (s : Flat19 n) : D3.simpleOf (shadowGraph20 s)=strongShadow (decode19 s) := by
  apply SimpleGraph.ext
  funext u v
  exact propext (shadow_edges_member20 s u v)

end SmallDiameterColoring.D3C65.Gain.Physical20
