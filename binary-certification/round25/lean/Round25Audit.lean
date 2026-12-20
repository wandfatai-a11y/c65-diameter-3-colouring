import Round25ControlStack
import Round25InputEntry
import Round25ControlCall
import Round25ControlFrame
import Round25ControlOuter
import Round25CostInput
import Round25CostTrace
import Round25DispatchPair
import Round25DispatchReadPair
import Round25DispatchResource
import Round25OutputHeader

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if modName.toString.startsWith "Round25" then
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
  logInfo m!"Round 25 theorem declarations audited: {names.size}"

#check SmallDiameterColoring.D3C65.c65_time_bound
#check SmallDiameterColoring.D3C65.Gain.c65g_time_bound
#check SmallDiameterColoring.D3C65.c65_identity_time_bound22
#print axioms SmallDiameterColoring.D3C65.c65_time_bound
#print axioms SmallDiameterColoring.D3C65.Gain.c65g_time_bound
#print axioms SmallDiameterColoring.D3C65.c65_identity_time_bound22
#check SmallDiameterColoring.SIM24.ordinary_lowered_with_exact_tariff
#check SmallDiameterColoring.SIM24.gain_lowered_with_exact_tariff
#check SmallDiameterColoring.SIM24.identity_lowered_with_exact_tariff
#check SmallDiameterColoring.SIM25.Cost.paid_expanded_trace
#check SmallDiameterColoring.SIM25.Output.ordinary_output_short
#check SmallDiameterColoring.SIM25.Output.gain_output_short

#check SmallDiameterColoring.SIM25.Input.load_and_project_environment
#check SmallDiameterColoring.SIM25.Control.dispatch_call_from_stack
