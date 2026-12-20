import Round26Fixtures

open SmallDiameterColoring SmallDiameterColoring.SIM26.Fixtures
open SIM14 SIM14.Propagation Exec
open D3C65.OrdinaryControl20 D3C65.Gain.Control21 D3C65.Gain.Physical19 D3C65.Gain.Physical20
open D3C65.Identity22

def cases : List ((n : Nat) × (String × State n)) :=
  [⟨1, "one-forced-color", [(0,2)]⟩, ⟨1,"one-empty-domain",[]⟩,
    ⟨2,"edge-two-forced-colors",[(0,0),(1,2)]⟩]

def additional : List Fixture :=
  cases.flatMap fun ⟨n,name,state⟩ =>
    let g := complete n
    let flat := ordinaryFlat20 g state
    let input := [edgesVal g,stateVal state,.nat n]
    let gain := [.nat n,stateVal flat.domains,pairsVal flat.tables]
    [⟨"o-"++name,"ordinary",n,name,input,articleControlProgram20,articleControlBody20⟩,
      ⟨"g-"++name,"gain",n,name,gain,gainControlProgram21,gainArticleBody21⟩,
      ⟨"i-"++name,"identity",n,name,input,program22,entry22⟩]

def main (args : List String) : IO Unit := do
  let some dest := args[0]? | throw (IO.userError "expected destination TSV")
  let rows ← additional.mapM (fun f => match fixtureQuickRow f with
    | .ok row => pure row
    | .error error => throw (IO.userError (f.id ++ " " ++ error)))
  IO.FS.writeFile dest ("id\tprogram\tinput_bits\texpected_output_bits\tcategory\tvertices\n" ++
    String.intercalate "\n" rows ++ "\n")
  IO.println s!"{rows.length} source fixtures"
