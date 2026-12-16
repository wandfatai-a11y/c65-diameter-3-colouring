import SmallDiameterColoring.C65GainObserved18
import SmallDiameterColoring.C65GainBranchRepresentation21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Solver18 SIM14
set_option maxRecDepth 12000
set_option maxHeartbeats 300000

theorem gain_expansion_vertices21 (p : Problem18) (bs : List (Branch18 p))
    (computed : expansion18 p=some bs) (b : Branch18 p) (member : b∈bs) :
    b.child.vertices≤ p.vertices := by
  cases native : nativeExpansion21 p with
  | none =>
    rw [←native_expansion_source21,native] at computed
    contradiction
  | some ns =>
    have source : ns.map NativeBranch21.toBranch=bs := by
      rw [←native_expansion_source21,native] at computed
      exact Option.some.inj computed
    rw [←source] at member
    obtain ⟨nb,_,rfl⟩:=List.mem_map.mp member
    rw [native_child_source21]
    exact native_branch_vertices21 nb

/-- All callbacks are bounded, including those rejected before recursive
expansion. These bounds use the original input once, rather than multiplying
size estimates down the recursion. -/
theorem gain_called_size_fuel21 {initial : Problem18} {fuel : Nat} {p : Problem18}
    (called : Called18 initial fuel p) : p.vertices≤ initial.vertices ∧ fuel≤ initial.vertices+1 := by
  induction called with
  | root =>
    have measure : initial.measure≤ initial.vertices := by
      simpa only [Problem18.measure,Fintype.card_fin] using
        (Finset.card_le_univ (s:=ternarySet initial.data))
    exact ⟨le_rfl,by omega⟩
  | child k p bs b previous hr computed member ih =>
    exact ⟨(gain_expansion_vertices21 p bs computed b member).trans ih.1,by omega⟩

end SmallDiameterColoring.D3C65.Gain.Control21
