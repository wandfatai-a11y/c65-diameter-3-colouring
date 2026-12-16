import SmallDiameterColoring.C65GainPhase18
import SmallDiameterColoring.C65PhaseCertified18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 Survival Persistence
open SmallDiameterColoring.C65.Geometry17
open scoped BigOperators

/-- Both recursive attempts are retained, including rejected children. -/
inductive PhaseTree18 (n : Nat) where
  | rejected (state : Instance n)
  | exit (state : Instance n)
  | step (state : Instance n) (pivot : Fin n) (color : Color)
      (short long : PhaseTree18 n)


def PhaseTree18.state {n : Nat} : PhaseTree18 n → Instance n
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

def PhaseTree18.exits {n : Nat} : PhaseTree18 n → List (Instance n)
  | .rejected _ => []
  | .exit s => [s]
  | .step _ _ _ l r => l.exits ++ r.exits

def lost18 {n : Nat} (initial current : Instance n) : Nat :=
  (ternarySet initial \ ternarySet current).card

def exit18 {n : Nat} (initial current : Instance n) : Bool :=
  decide ((ternarySet initial).card < 8192 * lost18 initial current)

def select18 {n : Nat} (initial current : Instance n)
    (paths : Finset (Route n)) : Option (Fin n × Color) :=
  let live := liveFamily paths Route.v Route.w ((ternarySet current))
  (bestSeed17 (activeVertices (encodedState initial)) (sourceScore live (routeWeight (shadowGraph initial) (encodedState initial)) Route.v)).map
    fun v => (v, chooseColor current v (currentTargets live (encodedState current) v))

/-- The two fallbacks are proved unreachable for the certified input below. -/
def grow18 {n : Nat} (initial : Instance n)
    (paths : Finset (Route n)) : Nat → Instance n → PhaseTree18 n
  | fuel, current =>
    if rejected current then .rejected current else
    if exit18 initial current then .exit current else
    match fuel with
    | 0 => .exit current
    | k+1 => match select18 initial current paths with
      | none => .exit current
      | some (v,c) => .step current v c
          (grow18 initial paths k (shortChild current v c))
          (grow18 initial paths k (child current v c))

theorem grow_state18 {n : Nat} (initial : Instance n)
    (paths : Finset (Route n)) (fuel : Nat) (current : Instance n) :
    (grow18 initial paths fuel current).state = current := by
  unfold grow18
  split <;> try rfl
  split <;> try rfl
  cases fuel with
  | zero => rfl
  | succ k => cases h : select18 initial current paths with
    | none => rfl
    | some vc => cases vc; rfl


end SmallDiameterColoring.D3C65.Gain.Phase18
