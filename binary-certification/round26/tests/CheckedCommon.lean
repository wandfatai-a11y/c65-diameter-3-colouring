import Round26Controller
import Round26TableAgreement

open SmallDiameterColoring SmallDiameterColoring.SIM26

private def checkOne (p : BinaryProgram) (name : String) (program : Nat)
    (input expected : String) (fuel : Nat) : IO Bool := do
  let packed := tagInput program (input.toList.map (· == '1'))
  match executeChecked p fuel (testInitial p packed) 0 with
  | .badPC =>
    IO.println s!"{name}: PC outside the ROM"
    return false
  | .exhausted =>
    IO.println s!"{name}: fuel exhausted at {fuel}"
    return false
  | .done count state =>
    let bits := fun k => tapeView state.tapes (bank k)
    let output := String.mk ((bits 1).map (fun b => if b then '1' else '0'))
    let clean := (List.range 96).all (fun k => k == 1 || (bits k).isEmpty)
    IO.println s!"{name}: FinTM2 steps={count} output={output} expected={expected} clean={clean}"
    return output == expected && clean

def main (args : List String) : IO Unit := do
  let p := commonBinary
  IO.println s!"table={p.table.size}"
  let mut ok := true
  match args with
  | [path,limit,selectors] =>
    let some fuel := limit.toNat? | throw (IO.userError "expected fuel")
    let file ← IO.FS.readFile path
    for line in (file.splitOn "\n").drop 1 do
      match line.trim.splitOn "\t" with
      | id::variant::input::expected::_ =>
        if selectors == "all" || (selectors.splitOn ",").contains id then
          let program := if variant == "ordinary" then 0 else if variant == "gain" then 1 else 2
          let passed ← checkOne p id program input expected fuel
          ok := ok && passed
      | _ => pure ()
  | [variant,input,expected,limit] =>
    let some program := variant.toNat? | throw (IO.userError "expected variant 0/1/2")
    let some fuel := limit.toNat? | throw (IO.userError "expected fuel")
    ok ← checkOne p variant program input expected fuel
  | _ => throw (IO.userError "expected TSV, fuel and cases, or variant, input, output and fuel")
  unless ok do throw (IO.userError "one or more test cases failed")

