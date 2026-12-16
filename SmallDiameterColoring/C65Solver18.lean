import SmallDiameterColoring.C65PreliminaryContracts18
import SmallDiameterColoring.C65FiniteQuotient18
import SmallDiameterColoring.C65OrdinaryPhase18
import SmallDiameterColoring.SearchLeaves

namespace SmallDiameterColoring.D3C65.Solver18
open Exec D3 Sampling Parameters18 Preliminary18 FiniteQuotient18

structure Problem18 where
  vertices : Nat
  graph : EGraph vertices
  state : State vertices

def Problem18.measure (p : Problem18) : Nat := mu p.state

def Problem18.Valid (p : Problem18) (f : Coloring p.vertices) : Prop :=
  SmallDiameterColoring.Valid p.graph.graph (sem p.state) f

def Admissible18 (p : Problem18) : Prop :=
  DiameterAtMostThree (simpleOf p.graph) ∧ Saturated p.graph p.state ∧ reject p.state=false

structure Branch18 (p : Problem18) where
  child : Problem18
  lift : Coloring child.vertices → Coloring p.vertices

def sameBranch18 (p : Problem18) (s : State p.vertices) : Branch18 p :=
  ⟨⟨p.vertices,p.graph,s⟩,id⟩

-- The raw equality trial is materialized and propagated before its rejection test.
def equalityTrial18 : (p : Problem18) → Fin p.vertices → Fin p.vertices → Option (Branch18 p)
  | ⟨0,G,s⟩,v,_ => nomatch v
  | ⟨k+1,G,s⟩,v,z =>
    if hne : v≠z then
      if ¬G.graph.Adj v z then
        let H := quotientGraph18 G v z hne
        let t := saturate H (quotientState18 s v z hne)
        some ⟨⟨k,H,t⟩,fun f u => f (owner18 v z hne u)⟩
      else none
    else none

def preliminaryBranches18 (p : Problem18) (r : Choice18 p.vertices) : List (Branch18 p) :=
  let ordinary := (straightChildren18 p.graph p.state r).map (sameBranch18 p)
  let equality := match r with
    | .b4 v z => (equalityTrial18 p v z).toList.filter (fun b => !reject b.child.state)
    | _ => []
  ordinary++equality

-- None means a terminal small regime. No external rule or sample supplier is an input.
def expansion18 (p : Problem18) : Option (List (Branch18 p)) :=
  if largeCheck18 p.measure then
    match Preliminary18.select18 p.graph p.state with
    | some r => some (preliminaryBranches18 p r)
    | none => (Controller18.ordinaryForest18 p.graph p.state).map
        (fun trees => (trees.flatMap Controller18.PhaseTree18.exits).map (sameBranch18 p))
  else none

-- Fuel is initialized to the propagated measure plus one. The zero fallback is
-- total and correct; it is proved unreachable in the certified large regime below.
def solveFuel18 : (fuel : Nat) → (p : Problem18) → Option (Coloring p.vertices)
  | 0,p => leafSolve p.graph p.state
  | k+1,p =>
    if reject p.state then none else
    match expansion18 p with
    | none => leafSolve p.graph p.state
    | some bs => bs.findSome? (fun b => (solveFuel18 k b.child).map b.lift)

def articleSolve18 {n : Nat} (G : EGraph n) (s : State n) : Option (Coloring n) :=
  let t := saturate G s
  solveFuel18 (mu t+1) ⟨n,G,t⟩

end SmallDiameterColoring.D3C65.Solver18
