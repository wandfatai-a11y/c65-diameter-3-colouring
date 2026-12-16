import SmallDiameterColoring.C65OrdinaryControlFrames20
import SmallDiameterColoring.C65OrdinaryCanonical19
import SmallDiameterColoring.C65SolverCorrectness18

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec SIM14 Solver18 Reconstruction20 Ordinary19
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def answerVal20 {n : Nat} : Option (Coloring n) → Value
  | none =>.nil
  | some f =>.pair (colorWords20 (coloringWords20 f)) .nil

def nativeExpansionVal20 (p : Problem18) : Value :=
  match nativeExpansion20 p with
  | none =>.nil
  | some bs =>.pair (listVal (bs.map NativeBranch20.value)) .nil

/-- Source refactoring with the two concrete frame constructors. No mathematical
branch is reflected into an arbitrary machine instruction. -/
def solveNative20 : (fuel : Nat) → (p : Problem18) → Option (Coloring p.vertices)
  | 0,p =>Sampling.leafSolve p.graph p.state
  | k+1,p =>
    if reject p.state then none else
      match nativeExpansion20 p with
      | none =>Sampling.leafSolve p.graph p.state
      | some bs =>bs.findSome? (fun b=>(solveNative20 k b.toBranch.child).map b.toBranch.lift)

theorem find_some_map20 {α β γ : Type} (f : α→β) (g : β→Option γ) (xs : List α) :
    (xs.map f).findSome? g=xs.findSome? (fun x=>g (f x)) := by
  induction xs with
  | nil =>rfl
  | cons x xs ih =>simp only [List.map_cons,List.findSome?_cons,ih]

theorem solve_native_source20 (fuel : Nat) (p : Problem18) : solveNative20 fuel p=solveFuel18 fuel p := by
  induction fuel generalizing p with
  | zero =>rfl
  | succ k ih =>
    simp only [solveNative20,solveFuel18]
    split
    · rfl
    · cases factory:nativeExpansion20 p with
      | none =>
        have source:expansion18 p=none :=by rw [←native_expansion_source20,factory];rfl
        rw [source]
      | some bs =>
        have source:expansion18 p=some (bs.map NativeBranch20.toBranch) :=by
          rw [←native_expansion_source20,factory];rfl
        rw [source]
        dsimp only
        rw [find_some_map20]
        have callbacks : (fun b:NativeBranch20 p=>(solveNative20 k b.toBranch.child).map b.toBranch.lift)=
            (fun b:NativeBranch20 p=>(solveFuel18 k b.toBranch.child).map b.toBranch.lift) :=by
          funext b
          rw [ih]
        rw [callbacks]

theorem native_expansion_children20 (p : Problem18) (hp:Admissible18 p) (hc:Canonical19 p)
    (bs : List (NativeBranch20 p)) (computed:nativeExpansion20 p=some bs)
    (b : NativeBranch20 p) (member:b∈bs) :
    Admissible18 b.toBranch.child ∧ Canonical19 b.toBranch.child := by
  have source:expansion18 p=some (bs.map NativeBranch20.toBranch) := by
    rw [←native_expansion_source20,computed];rfl
  have mb:b.toBranch∈bs.map NativeBranch20.toBranch :=List.mem_map.mpr ⟨b,member,rfl⟩
  exact ⟨(expansion_certified18 p hp _ source).admissible _ mb,
    expansion_canonical19 p hp hc _ source _ mb⟩

end SmallDiameterColoring.D3C65.OrdinaryControl20
