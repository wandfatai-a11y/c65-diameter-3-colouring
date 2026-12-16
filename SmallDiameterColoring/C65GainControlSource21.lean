import SmallDiameterColoring.C65GainControlFrames21
import SmallDiameterColoring.C65GainLeafExecution21
import SmallDiameterColoring.C65GainGlobalWork18

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SIM14.Catalog20 SIM14.SAT Solver18 Reconstruction20
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def answerVal21 {n : Nat} : Option (Coloring n) → Value
  | none => .nil
  | some f => .pair (colorWords20 (coloringWords20 f)) .nil

theorem materialized_answer_value21 {n : Nat} (answer : Option (Coloring n)) :
    gainColorsOption21 (answer.map (fun f => (List.finRange n).map f))=answerVal21 answer := by
  cases answer with
  | none => rfl
  | some f =>
    change Value.pair (listVal (((List.finRange n).map f).map colorVal15)) .nil=
      Value.pair (listVal ((coloringWords20 f).map Value.nat)) .nil
    simp only [coloringWords20,List.map_map,Function.comp_def,colorVal15]

/-- Source refactoring of the Gain solver. This definition is a specification
for the closed controller; it is never made a unit-cost machine instruction. -/
def solveNative21 : (fuel : Nat) → (p : Problem18) → Option (Coloring p.vertices)
  | 0,p => leaf18 p.data
  | k+1,p =>
    if rejected p.data then none else
      match nativeExpansion21 p with
      | none => leaf18 p.data
      | some bs => bs.findSome? (fun b => (solveNative21 k b.toBranch.child).map b.toBranch.lift)

theorem solve_native_source21 (fuel : Nat) (p : Problem18) : solveNative21 fuel p=solveFuel18 fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [solveNative21,solveFuel18]
    split
    · rfl
    · cases factory:nativeExpansion21 p with
      | none =>
        have source:expansion18 p=none := by rw [←native_expansion_source21,factory];rfl
        rw [source]
      | some bs =>
        have source:expansion18 p=some (bs.map NativeBranch21.toBranch) := by
          rw [←native_expansion_source21,factory];rfl
        rw [source]
        dsimp only
        rw [OrdinaryControl20.find_some_map20]
        have callbacks:(fun b:NativeBranch21 p => (solveNative21 k b.toBranch.child).map b.toBranch.lift)=
            (fun b:NativeBranch21 p => (solveFuel18 k b.toBranch.child).map b.toBranch.lift) := by
          funext b
          rw [ih]
        rw [callbacks]

theorem native_surviving_child21 (p : Problem18) (admissible:Admissible18 p)
    (bs : List (NativeBranch21 p)) (computed:nativeExpansion21 p=some bs)
    (b : NativeBranch21 p) (member:b∈bs) (survives:rejected b.toBranch.child.data=false) :
    Admissible18 b.toBranch.child ∧ b.toBranch.child.measure+1≤p.measure := by
  have source:expansion18 p=some (bs.map NativeBranch21.toBranch) := by
    rw [←native_expansion_source21,computed];rfl
  exact expansion_surviving18 p admissible _ source b.toBranch (List.mem_map.mpr ⟨b,member,rfl⟩) survives

theorem gain_leaf_answer_execution21 {n : Nat} (s : Physical19.Flat19 n)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun gainLeafProgram21 [.nat n,SIM14.Propagation.stateVal s.domains,pairsVal s.tables] gainLeafBody21
      (answerVal21 (leaf18 (Physical19.decode19 s))) (gainLeafFee21 s) := by
  simpa only [materialized_answer_value21] using gain_leaf_source_execution21 s hl ht bound

end SmallDiameterColoring.D3C65.Gain.Control21
