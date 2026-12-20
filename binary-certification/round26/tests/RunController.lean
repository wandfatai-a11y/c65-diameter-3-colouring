import Round26Controller
import Round26Fixtures

namespace SmallDiameterColoring.SIM26.Tests
open Fixtures

def programs : List (String × BinaryProgram) :=
  [("common",commonBinary),("ordinary",ordinaryBinary),("gain",gainBinary),("identity",identityBinary)]

def testRow (yes no : Nat) : Test → List Nat
  | .empty k => [6,k,yes,no]
  | .head k b => [7,k,b.toNat,yes,no]
  | .not t => testRow no yes t

def row : Instr → List Nat
  | .halt => [0]
  | .jump j => [1,j]
  | .step (.push bank b) j => [2,bank,b.toNat,j]
  | .step (.pop bank) j => [3,bank,j]
  | .step (.transfer src dst) j => [4,src,dst,j]
  | .select bank ifEmpty ifPresent => [5,bank,ifEmpty,ifPresent]
  | .test t yes no => testRow yes no t

/-- Export the finite ROM one row at a time, or run a bit word in Lean. -/
def drive (args : List String) : IO Unit := do
  match args with
  | ["rom", algorithm, path] =>
    let some (_, p) := programs.find? (·.1 == algorithm) |
      throw (IO.userError "unknown algorithm")
    IO.FS.withFile path .write fun stream => do
      stream.putStrLn (toString p.start)
      for op in p.table do
        stream.putStrLn (String.intercalate " " ((row op).map toString))
    IO.println ("ROM rows " ++ toString p.table.size)
  | [algorithm, input, budget] =>
    let some (_, p) := programs.find? (·.1 == algorithm) |
      throw (IO.userError "unknown algorithm")
    let some fuel := budget.toNat? | throw (IO.userError "invalid fuel")
    let bits := input.toList.map (· == '1')
    let (n, halt, output, fault) := executeTable p bits fuel
    IO.println (String.intercalate "\t" [algorithm, toString halt, bitsText output, toString n, bitsText fault])
  | _ => throw (IO.userError "usage: rom algorithm path | algorithm input bits-fuel")

end SmallDiameterColoring.SIM26.Tests








