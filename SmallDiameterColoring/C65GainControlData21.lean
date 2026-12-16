import SmallDiameterColoring.C65GainSolverCorrect18
import SmallDiameterColoring.C65GainMergeBound20
import SmallDiameterColoring.C65OrdinaryLiftCorrect20

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 SIM14 SIM14.Propagation Solver18 Phase18 Physical19 Physical20
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

/-- Source-side branch specification with two finite frame forms. An Instance
is a mathematical specification here, not a free machine instruction. -/
inductive NativeBranch21 : Problem18 → Type
  | same (p : Problem18) (I : Instance p.vertices) : NativeBranch21 p
  | merge {k : Nat} (I : Instance (k+1)) (x y : Fin (k+1))
      (ne : x≠y) (h : Palette) : NativeBranch21 ⟨k+1,I⟩

def NativeBranch21.child : {p : Problem18} → NativeBranch21 p → Problem18
  | _,.same p I => ⟨p.vertices,I⟩
  | _,.merge I x y ne h => ⟨_,mergeGain18 I x y ne h⟩

def NativeBranch21.toBranch : {p : Problem18} → NativeBranch21 p → Branch18 p
  | _,.same p I => sameBranch18 p I
  | _,.merge I x y ne h => ⟨⟨_,mergeGain18 I x y ne h⟩,mergeLift18 x y ne h⟩

theorem native_child_source21 {p : Problem18} (b : NativeBranch21 p) :
    b.toBranch.child=b.child := by
  cases b <;> rfl

/-- The frame contains indices and three palette words, never a closure. -/
def NativeBranch21.frameVal : {p : Problem18} → NativeBranch21 p → Value
  | _,.same _ _ => listVal [.nat 0]
  | _,.merge (k:=k) _ x y _ h =>
      listVal [.nat 1,.nat x.val,.nat y.val,.nat (k+1),tripleValue20 (tripleOf20 h)]

def nativeMerge21 : (p : Problem18) → Fin p.vertices → Fin p.vertices → Palette → Option (NativeBranch21 p)
  | ⟨0,_⟩,x,_,_ => nomatch x
  | ⟨k+1,I⟩,x,y,h => if ne:x≠y then some (.merge I x y ne h) else none

theorem native_merge_source21 (p : Problem18) (x y : Fin p.vertices) (h : Palette) :
    (nativeMerge21 p x y h).map NativeBranch21.toBranch=mergeTrial18 p x y h := by
  rcases p with ⟨n,I⟩
  cases n with
  | zero => exact Fin.elim0 x
  | succ k =>
      unfold nativeMerge21 mergeTrial18
      dsimp only
      split <;> rfl

def nativePreliminary21 (p : Problem18) : Rule18 p.vertices → List (NativeBranch21 p)
  | .b1 v => (b1ChildrenGain18 p.data v).map (.same p)
  | .path v =>
      let c:=chooseColor p.data v (pathTargets18 p.data v)
      [.same p (shortChild p.data v c),.same p (child p.data v c)]
  | .b4 x y h =>
      (nativeMerge21 p x y h).toList ++
        ((unequalColorPairs18 h).map fun st => .same p (twoChild p.data x y st.1 st.2))

theorem native_preliminary_source21 (p : Problem18) (r : Rule18 p.vertices) :
    (nativePreliminary21 p r).map NativeBranch21.toBranch=preliminaryBranches18 p r := by
  cases r with
  | b1 v => rfl
  | path v => rfl
  | b4 x y h =>
      unfold nativePreliminary21 preliminaryBranches18
      dsimp only
      rw [List.map_append,List.map_map]
      have eq:=native_merge_source21 p x y h
      cases found:nativeMerge21 p x y h with
      | none =>
          simp only [found,Option.map] at eq
          rw [←eq]
          rfl
      | some b =>
          simp only [found,Option.map] at eq
          rw [←eq]
          rfl

def nativeExpansion21 (p : Problem18) : Option (List (NativeBranch21 p)) :=
  if Parameters18.largeCheck18 p.measure then
    match selectRule18 p.data with
    | some r => some (nativePreliminary21 p r)
    | none => (gainForest18 p.data).map
        (fun trees => (trees.flatMap PhaseTree18.exits).map (.same p))
  else none

theorem native_expansion_source21 (p : Problem18) :
    (nativeExpansion21 p).map (List.map NativeBranch21.toBranch)=expansion18 p := by
  unfold nativeExpansion21 expansion18
  split
  · cases selectRule18 p.data with
    | some r => simp only [Option.map,native_preliminary_source21]
    | none =>
        cases gainForest18 p.data with
        | none => rfl
        | some trees => simp only [Option.map,List.map_map,Function.comp_def,NativeBranch21.toBranch]
  · rfl

end SmallDiameterColoring.D3C65.Gain.Control21
