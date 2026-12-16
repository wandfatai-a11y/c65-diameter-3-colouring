import SmallDiameterColoring.C65GainSelection18
import SmallDiameterColoring.C65GainTerminal17

namespace SmallDiameterColoring.D3C65.Gain.Solver18
open Exec D3 Sampling Parameters18 Phase18

structure Problem18 where
  vertices : Nat
  data : Instance vertices

def Problem18.measure (p : Problem18) : Nat := (ternarySet p.data).card
def Problem18.Models (p : Problem18) (f : Coloring p.vertices) : Prop := Gain.Models p.data f

def Admissible18 (p : Problem18) : Prop :=
  DiameterAtMostThree (strongShadow p.data) ∧ Closed p.data ∧ rejected p.data=false

structure Branch18 (p : Problem18) where
  child : Problem18
  lift : Coloring child.vertices → Coloring p.vertices

def sameBranch18 (p : Problem18) (J : Instance p.vertices) : Branch18 p :=
  ⟨⟨p.vertices,J⟩,id⟩

def mergeTrial18 : (p : Problem18) → Fin p.vertices → Fin p.vertices → Palette → Option (Branch18 p)
  | ⟨0,I⟩,x,_,_ => nomatch x
  | ⟨k+1,I⟩,x,y,h =>
    if ne : x≠y then some ⟨⟨k,mergeGain18 I x y ne h⟩,mergeLift18 x y ne h⟩ else none

def unequalColorPairs18 (h : Palette) : List (Color × Color) :=
  (List.finRange 3).flatMap (fun s => ((List.finRange 3).filter (fun t => decide (t≠h s))).map (s,·))

theorem unequalColorPairs_exact18 (h : Palette) (s t : Color) :
    (s,t)∈unequalColorPairs18 h ↔ (s,t)∈unequalPairs h := by
  simp [unequalColorPairs18,unequalPairs,List.mem_flatMap,List.mem_ofFn]

def preliminaryBranches18 (p : Problem18) : Rule18 p.vertices → List (Branch18 p)
  | .b1 v => (b1ChildrenGain18 p.data v).map (sameBranch18 p)
  | .path v =>
    let c := chooseColor p.data v (pathTargets18 p.data v)
    [sameBranch18 p (shortChild p.data v c),sameBranch18 p (child p.data v c)]
  | .b4 x y h =>
    (mergeTrial18 p x y h).toList ++
      ((unequalColorPairs18 h).map fun st => sameBranch18 p (twoChild p.data x y st.1 st.2))

-- Every attempted child is retained; rejection is handled by solveFuel18.
def expansion18 (p : Problem18) : Option (List (Branch18 p)) :=
  if largeCheck18 p.measure then
    match selectRule18 p.data with
    | some r => some (preliminaryBranches18 p r)
    | none => (gainForest18 p.data).map
        (fun trees => (trees.flatMap PhaseTree18.exits).map (sameBranch18 p))
  else none

-- The finite small case guesses only the currently ternary vertices and then
-- calls the already checked polynomial gain 2-SAT terminal, not a new solver.
def leaf18 {n : Nat} (I : Instance n) : Option (Coloring n) :=
  let seeds := ternaryVertices (encodedState I)
  (colorings seeds).findSome? (fun guess =>
    (terminal (sampleChild I seeds guess)).map TerminalWitness.query)

def solveFuel18 : (fuel : Nat) → (p : Problem18) → Option (Coloring p.vertices)
  | 0,p => leaf18 p.data
  | k+1,p =>
    if rejected p.data then none else
    match expansion18 p with
    | none => leaf18 p.data
    | some bs => bs.findSome? (fun b => (solveFuel18 k b.child).map b.lift)

def articleSolve18 {n : Nat} (I : Instance n) : Option (Coloring n) :=
  let J := close I
  solveFuel18 ((ternarySet J).card+1) ⟨n,J⟩

end SmallDiameterColoring.D3C65.Gain.Solver18
