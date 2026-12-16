import SmallDiameterColoring.C65PhysicalInput19
import SmallDiameterColoring.C65OrdinaryCanonical19
import SmallDiameterColoring.C65OrdinaryControlData20

namespace SmallDiameterColoring.D3C65.InputBounds20
open Exec SIM14 SIM14.Propagation SIM14.Input15 CommonMemory14
open Solver18 Ordinary19
open SIM16.BinaryInput
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

-- All occurrences of physical rows are charged, including duplicates. These
-- statements neither change the wire15 codec nor make initialization free.
theorem edges_weight20 {n : Nat} (G : EGraph n) :
    inputWeight15 (edgesVal G)≤1+G.edges.length*(2*n+4) := by
  have words : ∀v∈G.edges.map (fun e => pairVal (indexPair e)),inputWeight15 v≤2*n+3 := by
    intro v member
    obtain ⟨⟨a,b⟩,_,rfl⟩:=List.mem_map.mp member
    have ha:=a.isLt;have hb:=b.isLt
    have sa:=pointer_size_le_self a.val;have sb:=pointer_size_le_self b.val
    dsimp only [indexPair,pairVal,inputWeight15]
    omega
  have bound:=inputWeight_list15 _ _ words
  simpa only [edgesVal,pairsVal,List.map_map,List.length_map,Nat.add_assoc,Nat.reduceAdd] using bound

theorem state_weight20 {n : Nat} (s : State n) :
    inputWeight15 (stateVal s)≤1+s.length*(n+6) := by
  have words : ∀v∈s.map (fun e => pairVal (indexPair e)),inputWeight15 v≤n+5 := by
    intro v member
    obtain ⟨⟨a,b⟩,_,rfl⟩:=List.mem_map.mp member
    have ha:=a.isLt;have hb:=b.isLt
    have sa:=pointer_size_le_self a.val;have sb:=pointer_size_le_self b.val
    dsimp only [indexPair,pairVal,inputWeight15]
    omega
  have bound:=inputWeight_list15 _ _ words
  simpa only [stateVal,pairsVal,List.map_map,List.length_map,Nat.add_assoc,Nat.reduceAdd] using bound

theorem graph_input_weight_size20 (p : Problem18) :
    inputWeight15 (graphInputValue15 p.graph p.state)≤10*(inputSize18 p+10)^2 := by
  have edges:=edges_weight20 p.graph
  have state:=state_weight20 p.state
  have header:=pointer_size_le_self p.vertices
  let S:=inputSize18 p
  have hn : p.vertices≤S := by dsimp only [S,inputSize18];omega
  have he : p.graph.edges.length≤S := by dsimp only [S,inputSize18];omega
  have hl : p.state.length≤S := by dsimp only [S,inputSize18];omega
  calc
    inputWeight15 (graphInputValue15 p.graph p.state)≤
        (1+p.graph.edges.length*(2*p.vertices+4))+(1+p.state.length*(p.vertices+6))+p.vertices+5 := by
      dsimp only [graphInputValue15,listVal,List.foldr,inputWeight15]
      omega
    _≤(1+S*(2*S+4))+(1+S*(S+6))+S+5 := by gcongr
    _≤10*(inputSize18 p+10)^2 := by change _≤10*(S+10)^2;nlinarith

theorem problem_weight_eq_graph20 (p : Problem18) :
    inputWeight15 (OrdinaryControl20.problemVal20 p)=inputWeight15 (graphInputValue15 p.graph p.state) := by
  dsimp only [OrdinaryControl20.problemVal20,graphInputValue15,listVal,List.foldr,inputWeight15]
  omega

theorem problem_input_weight_size20 (p : Problem18) :
    inputWeight15 (OrdinaryControl20.problemVal20 p)≤10*(inputSize18 p+10)^2 := by
  rw [problem_weight_eq_graph20]
  exact graph_input_weight_size20 p

theorem wire_weight_eq_graph20 (p : Problem18) :
    inputWeight15 (wireValue15 p.graph p.state)=inputWeight15 (graphInputValue15 p.graph p.state) := by
  have edges:=flat_input_weight15 (p.graph.edges.map indexPair)
  have state:=flat_input_weight15 (p.state.map indexPair)
  change inputWeight15 (listVal (flatPairWords15 (p.graph.edges.map indexPair)))=inputWeight15 (edgesVal p.graph) at edges
  change inputWeight15 (listVal (flatPairWords15 (p.state.map indexPair)))=inputWeight15 (stateVal p.state) at state
  dsimp only [wireValue15,graphInputValue15,listVal,List.foldr,inputWeight15] at *
  omega

theorem wire_input_weight_size20 (p : Problem18) :
    inputWeight15 (wireValue15 p.graph p.state)≤10*(inputSize18 p+10)^2 := by
  rw [wire_weight_eq_graph20]
  exact graph_input_weight_size20 p

theorem graph_input_bits_size20 (p : Problem18) :
    (valueBits (graphInputValue15 p.graph p.state)).length≤30*(inputSize18 p+10)^2 := by
  have bits:=(valueBits_length _).trans (Nat.mul_le_mul_left 3 (graph_input_weight_size20 p))
  omega

theorem problem_input_bits_size20 (p : Problem18) :
    (valueBits (OrdinaryControl20.problemVal20 p)).length≤30*(inputSize18 p+10)^2 := by
  have bits:=(valueBits_length _).trans (Nat.mul_le_mul_left 3 (problem_input_weight_size20 p))
  omega

theorem wire_input_bits_size20 (p : Problem18) :
    (valueBits (wireValue15 p.graph p.state)).length≤30*(inputSize18 p+10)^2 := by
  have bits:=(valueBits_length _).trans (Nat.mul_le_mul_left 3 (wire_input_weight_size20 p))
  omega

theorem input_size_canonical20 (p : Problem18) (canonical : Canonical19 p) :
    inputSize18 p≤(p.vertices+5)^2 := by
  obtain ⟨state,edges⟩:=canonical
  unfold inputSize18
  nlinarith

theorem graph_input_weight_canonical20 (p : Problem18) (canonical : Canonical19 p) :
    inputWeight15 (graphInputValue15 p.graph p.state)≤20*(p.vertices+5)^3 :=
  graph_input_weight15 p.graph p.state canonical.1 canonical.2

theorem problem_input_weight_canonical20 (p : Problem18) (canonical : Canonical19 p) :
    inputWeight15 (OrdinaryControl20.problemVal20 p)≤20*(p.vertices+5)^3 := by
  rw [problem_weight_eq_graph20]
  exact graph_input_weight_canonical20 p canonical

theorem wire_input_weight_canonical20 (p : Problem18) (canonical : Canonical19 p) :
    inputWeight15 (wireValue15 p.graph p.state)≤20*(p.vertices+5)^3 := by
  rw [wire_weight_eq_graph20]
  exact graph_input_weight_canonical20 p canonical

theorem problem_input_bits_canonical20 (p : Problem18) (canonical : Canonical19 p) :
    (valueBits (OrdinaryControl20.problemVal20 p)).length≤60*(p.vertices+5)^3 := by
  have bits:=(valueBits_length _).trans (Nat.mul_le_mul_left 3 (problem_input_weight_canonical20 p canonical))
  omega

theorem graph_input_bits_canonical20 (p : Problem18) (canonical : Canonical19 p) :
    (valueBits (graphInputValue15 p.graph p.state)).length≤60*(p.vertices+5)^3 := by
  have bits:=(valueBits_length _).trans (Nat.mul_le_mul_left 3 (graph_input_weight_canonical20 p canonical))
  omega

theorem wire_input_bits_canonical20 (p : Problem18) (canonical : Canonical19 p) :
    (valueBits (wireValue15 p.graph p.state)).length≤60*(p.vertices+5)^3 := by
  have bits:=(valueBits_length _).trans (Nat.mul_le_mul_left 3 (wire_input_weight_canonical20 p canonical))
  omega

theorem ordinary_size_canonical20 (p : Problem18) (canonical : Canonical19 p) :
    Physical19.ordinarySize19 p.graph p.state≤100*(p.vertices+5)^3 := by
  rw [Physical19.ordinary_size_exact19]
  have bits:=wire_input_bits_canonical20 p canonical
  have lower := Nat.le_self_pow (by decide : (3 : Nat) ≠ 0) (p.vertices+5)
  have header : p.vertices+1≤40*(p.vertices+5)^3 := by omega
  omega

end SmallDiameterColoring.D3C65.InputBounds20
