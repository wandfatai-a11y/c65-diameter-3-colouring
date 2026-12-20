import Round25CostInput
import Round23IO
import SmallDiameterColoring.C65IdentityProgram22

namespace SmallDiameterColoring.SIM26.Fixtures
open SIM14 CommonMemory14 HeapControl14 SIM14.Propagation
open D3C65.OrdinaryControl20 D3C65.Gain.Control21 D3C65.Gain.Physical19 D3C65.Gain.Physical20
open D3C65.Identity22 Exec

def complete (n : Nat) : EGraph n where
  edges := (List.finRange n).flatMap fun a => ((List.finRange n).filter (· != a)).map (a, ·)
  symm := by
    intro a b h
    have pairMem : ∀ x y : Fin n,
        (x,y) ∈ (List.finRange n).flatMap (fun a =>
          ((List.finRange n).filter (· != a)).map (a, ·)) ↔ y ≠ x := by
      intro x y
      simp [List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_filter]
    exact (pairMem b a).mpr ((pairMem a b).mp h).symm
  irrefl := by
    intro a
    simp [List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_filter]

structure SourceStats where
  steps : Nat := 0
  indexAboveZero : Nat := 0
  callCount : Nat := 0
  maxFrames : Nat := 0

/-- The original first-order source machine, evaluated only to generate
    expected outputs for tests. This evaluator is outside the FinTM2. -/
def sourceRun (p : Program) (n : Nat) : Nat → HeapControl14.Config → SourceStats →
    Except String (List Bool × SourceStats)
  | 0, _, _ => .error "source fixture fuel exhausted"
  | fuel+1, cfg, stats =>
    match dataStep p cfg with
    | none =>
      match cfg.mode, cfg.stack with
      | .ret ptr, [] =>
        match SIM23.readAnswer cfg.heap n ptr with
        | some word => .ok (word, stats)
        | none => .error "source fixture result has invalid format"
      | _, _ => .error "source fixture encountered operational failure"
    | some next =>
      let varCount : Nat := match cfg.mode with
        | .eval _ (.var (_+1)) => 1
        | _ => 0
      let callCount : Nat := match cfg.mode, cfg.stack with
        | .retArgs _, .call _ :: _ => 1
        | _, _ => 0
      sourceRun p n fuel next
        ⟨stats.steps+1, stats.indexAboveZero+varCount, stats.callCount+callCount,
          max stats.maxFrames next.stack.length⟩

structure Fixture where
  id : String
  algorithm : String
  n : Nat
  category : String
  env : List Value
  program : Program
  entry : Expr

def graphCases : List ((n : Nat) × (String × State n)) :=
  [⟨0, "empty", []⟩,
   ⟨2, "unsat-edge-same-singleton", [(0,0),(1,0)]⟩,
   ⟨2, "sat-edge-singleton-propagation", [(0,1),(1,0),(1,1),(1,2)]⟩,
   ⟨3, "sat-triangle-three-colors", atoms 3⟩]

def fixtures : List Fixture :=
  graphCases.flatMap fun ⟨n, category, state⟩ =>
    let g := complete n
    let flat := ordinaryFlat20 g state
    let ordinaryEnv := [edgesVal g,stateVal state,.nat n]
    let gainEnv := [.nat n,stateVal flat.domains,pairsVal flat.tables]
    [⟨"o-"++category,"ordinary",n,category,ordinaryEnv,articleControlProgram20,articleControlBody20⟩,
     ⟨"g-"++category,"gain",n,category,gainEnv,gainControlProgram21,gainArticleBody21⟩,
     ⟨"i-"++category,"identity",n,category,ordinaryEnv,program22,entry22⟩]

def bitsText (bits : List Bool) : String :=
  String.mk (bits.map fun b => if b then '1' else '0')

/- The direct evaluator runs the very same published first-order expression
    and catalogue, with values as its test-only storage representation. -/
mutual
def evalValue (p : Program) : Nat → List Value → Expr → Option Value
  | 0, _, _ => none
  | fuel+1, env, expr =>
    match expr with
    | .var i => env[i]?
    | .lit n => some (.nat n)
    | .nil => some .nil
    | .pair a b => return .pair (← evalValue p fuel env a) (← evalValue p fuel env b)
    | .fst e => do
      let .pair a _ ← evalValue p fuel env e | none
      return a
    | .snd e => do
      let .pair _ b ← evalValue p fuel env e | none
      return b
    | .isnil e => return boolVal ((← evalValue p fuel env e) == .nil)
    | .bin op a b => do
      let .nat x ← evalValue p fuel env a | none
      let .nat y ← evalValue p fuel env b | none
      return .nat (evalOp op x y)
    | .ite e y n => do
      let .nat condition ← evalValue p fuel env e | none
      evalValue p fuel env (if condition = 0 then n else y)
    | .letE e k => do
      let a ← evalValue p fuel env e
      evalValue p fuel (a::env) k
    | .call k es => do
      let body ← lookup p k
      let vals ← evalArgs p fuel env es
      evalValue p fuel vals body

def evalArgs (p : Program) : Nat → List Value → List Expr → Option (List Value)
  | 0, _, _ => none
  | _, _, [] => some []
  | fuel+1, env, e::es => return (← evalValue p fuel env e)::(← evalArgs p fuel env es)
end

def unpackAnswer (n : Nat) (v : Value) : Option (List Bool) :=
  let init := initialize15 [] v
  SIM23.readAnswer init.memory n init.root

def fixtureQuickRow (f : Fixture) : Except String String := do
  let some result := evalValue f.program 20000 f.env f.entry |
    throw "direct source evaluator exhausted fuel or reached invalid data"
  let some answer := unpackAnswer f.n result | throw "malformed source answer"
  let input := SIM25.Cost.expandedWire f.env
  pure (String.intercalate "\t"
    [f.id, f.algorithm, bitsText input, bitsText answer, f.category, toString f.n])

def runQuickFixtures : IO Unit := do
  IO.println "id\tprogram\tinput_bits\texpected_output_bits\tcategory\tvertices"
  for f in fixtures do
    match fixtureQuickRow f with
    | .ok row => IO.println row
    | .error description => throw (IO.userError (f.id ++ " " ++ description))

def fixtureRow (f : Fixture) : Except String String := do
  let init := initialize15 [] (listVal f.env)
  let (answer, stats) ← sourceRun f.program f.n 1000000 ⟨init.memory,.eval init.root f.entry,[]⟩ {}
  let input := SIM25.Cost.expandedWire f.env
  pure (String.intercalate "\t"
    [f.id, f.algorithm, bitsText input, bitsText answer, f.category, toString f.n,
     toString stats.steps, toString stats.indexAboveZero, toString stats.callCount, toString stats.maxFrames])

def fixtureHeader : String :=
  "id\tprogram\tinput_bits\texpected_output_bits\tcategory\tvertices\tsource_steps\tsource_var_gt_zero\tsource_calls\tsource_max_frames"

def runFixtures : IO Unit := do
  IO.println fixtureHeader
  for f in fixtures do
    match fixtureRow f with
    | .ok row => IO.println row
    | .error description => throw (IO.userError (f.id ++ " " ++ description))

end SmallDiameterColoring.SIM26.Fixtures




