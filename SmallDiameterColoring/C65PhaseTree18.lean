import SmallDiameterColoring.C65OnePhase17
import SmallDiameterColoring.DeterministicCandidates

namespace SmallDiameterColoring.D3C65.Controller18
open Exec D3 Survival Persistence Collective Macro
open SmallDiameterColoring.C65.Geometry17

/-- Both recursive attempts are retained, including rejected children. -/
inductive PhaseTree18 (n : Nat) where
  | rejected (state : State n)
  | exit (state : State n)
  | step (state : State n) (pivot : Fin n) (color : Color)
      (short long : PhaseTree18 n)
  deriving Inhabited

def PhaseTree18.state {n : Nat} : PhaseTree18 n → State n
  | .rejected s | .exit s | .step s _ _ _ _ => s

/-- An address records every attempted child; false is the short branch. -/
def PhaseTree18.at {n : Nat} : PhaseTree18 n → List Bool → Option (PhaseTree18 n)
  | t, [] => some t
  | .step _ _ _ left right, b::bs => (if b then right else left).at bs
  | _, _::_ => none

def PhaseTree18.addresses {n : Nat} : PhaseTree18 n → List (List Bool)
  | .rejected _ | .exit _ => [[]]
  | .step _ _ _ left right => [] ::
      ((left.addresses.map (false :: ·)) ++ (right.addresses.map (true :: ·)))

def PhaseTree18.exits {n : Nat} : PhaseTree18 n → List (State n)
  | .rejected _ => []
  | .exit s => [s]
  | .step _ _ _ l r => l.exits ++ r.exits

def lost18 {n : Nat} (initial current : State n) : Nat :=
  (activeSet initial \ activeSet current).card

def exit18 {n : Nat} (initial current : State n) : Bool :=
  decide (mu initial < 8192 * lost18 initial current)

def select18 {n : Nat} (G : EGraph n) (initial current : State n)
    (paths : Finset (Route n)) : Option (Fin n × Color) :=
  let live := liveFamily paths Route.v Route.w (activeSet current)
  (bestSeed17 (activeVertices initial) (sourceScore live (routeWeight G initial) Route.v)).map
    fun v => (v, chooseColor G current v (currentTargets live current v))

/-- The two fallbacks are proved unreachable for the certified input below. -/
def grow18 {n : Nat} (G : EGraph n) (initial : State n)
    (paths : Finset (Route n)) : Nat → State n → PhaseTree18 n
  | fuel, current =>
    if reject current then .rejected current else
    if exit18 initial current then .exit current else
    match fuel with
    | 0 => .exit current
    | k+1 => match select18 G initial current paths with
      | none => .exit current
      | some (v,c) => .step current v c
          (grow18 G initial paths k (shortChild G current v c))
          (grow18 G initial paths k (child G current v c))

theorem grow_state18 {n : Nat} (G : EGraph n) (initial : State n)
    (paths : Finset (Route n)) (fuel : Nat) (current : State n) :
    (grow18 G initial paths fuel current).state = current := by
  unfold grow18
  split <;> try rfl
  split <;> try rfl
  cases fuel with
  | zero => rfl
  | succ k => cases h : select18 G initial current paths with
    | none => rfl
    | some vc => cases vc; rfl

end SmallDiameterColoring.D3C65.Controller18
