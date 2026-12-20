import Round26Controller
import Round26Fixtures
import Round26Heap
import Round26HeapBound
import Round26HeapInvariant
import Round26Inventory
import Round26Machine
import Round26MicroBound
import Round26Output
import Round26OutputTests
import Round26TableAgreement
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if modName.toString.startsWith "Round26" then
        match info with
        | .thmInfo _ => names := names.push name
        | .axiomInfo _ =>
          if info.isUnsafe || name.isInternal then
            logInfo m!"Compiler internal axiom entry {name} in {modName} (unsafe={info.isUnsafe})"
          else
            throwError "Unexpected axiom {name} in {modName}"
        | _ => pure ()
  for name in names.qsort Name.quickLt do
    elabCommand (← `(command| #print axioms $(mkIdent name)))
  logInfo m!"Round 26 theorem declarations audited: {names.size}"

#check SmallDiameterColoring.D3C65.c65_time_bound
#check SmallDiameterColoring.D3C65.Gain.c65g_time_bound
#check SmallDiameterColoring.D3C65.c65_identity_time_bound22
#print axioms SmallDiameterColoring.D3C65.c65_time_bound
#print axioms SmallDiameterColoring.D3C65.Gain.c65g_time_bound
#print axioms SmallDiameterColoring.D3C65.c65_identity_time_bound22
#check SmallDiameterColoring.SIM26.commonMachine
#check SmallDiameterColoring.SIM26.Inventory.classifier_covers
#check SmallDiameterColoring.SIM26.Inventory.reachable_boolean_row
#check SmallDiameterColoring.SIM26.checked_halt_tapes_real
#check SmallDiameterColoring.SIM26.billed_wire_heap
#check SmallDiameterColoring.SIM26.binary_micro_bound
