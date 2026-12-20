import Round26Controller
import Round25CostInput
import Round26TableAgreement

open SmallDiameterColoring SmallDiameterColoring.SIM14 SmallDiameterColoring.SIM25.Cost
open SmallDiameterColoring.SIM26

def nested : Program :=
  [(101,.call 102 [.var 2,.var 1,.var 0]),
   (102,.pair (.pair (.var 0) (.pair (.var 1) (.pair (.var 2) .nil))) .nil)]

def note (tag : String) (result : Nat × Bool × List Bool × List Bool) : IO Unit := do
  IO.println s!"{tag}: steps={result.1}, halted={result.2.1}, output={result.2.2.1}, fault={result.2.2.2}"

def main : IO Unit := do
  let p := binaryProgram nested (.call 101 [.lit 1,.lit 2,.lit 0])
  IO.println s!"ROM words: {p.table.size}"
  let run := executeTable p (expandedWire []) 10000000
  note "nested calls with variable indices 1 and 2" run
  unless run.2.1 && run.2.2.1 == [true,false,false,false,true,true,false] &&
      run.2.2.2.isEmpty do
    throw <| IO.userError "nested controller answer mismatch"
  match executeChecked p 10000000 (testInitial p (expandedWire [])) 0 with
  | .done count last =>
    let out := tapeView last.tapes (1 : Banks)
    let clean := (List.range 96).all (fun k => k == 1 || (tapeView last.tapes (bank k)).isEmpty)
    unless count == run.1+1 && out == run.2.2.1 && clean do
      throw <| IO.userError "checked FinTM2 trace differs from table run"
    IO.println s!"checked FinTM2 steps={count} clean={clean}"
  | .badPC => throw <| IO.userError "invalid PC in checked run"
  | .exhausted => throw <| IO.userError "fuel exhausted in checked run"
  let bad := executeTable p [true] 1000000
  note "malformed serialized input" bad
  unless bad.2.1 && bad.2.2.1.isEmpty && !bad.2.2.2.isEmpty do
    throw <| IO.userError "malformed input fault mismatch"


