import Round24ArithmeticCompare
import Round24ArithmeticMultiply
import Round24ArithmeticSubtract
import Round24ControlBootRead
import Round24ControlMemory
import Round24ControlTaggedRead
import Round24CostApplications
import Round24CostMicro
import Round24Smoke

open Lean Elab Command

#check SmallDiameterColoring.SIM24.Loader.load_value
#check SmallDiameterColoring.SIM24.Control.load_read_root_quadratic
#check SmallDiameterColoring.SIM24.Emit.emit_reconstructed_ordinary
#check SmallDiameterColoring.SIM24.Emit.emit_reconstructed_gain
#check SmallDiameterColoring.SIM24.ordinary_lowered_with_exact_tariff
#check SmallDiameterColoring.SIM24.gain_lowered_with_exact_tariff
#check SmallDiameterColoring.SIM24.identity_lowered_with_exact_tariff
#check SmallDiameterColoring.SIM24.fintm2_paid_composition
#check SmallDiameterColoring.SIM24.finite_global_budget
#check SmallDiameterColoring.SIM24.bounded_micro_trace

run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if modName.toString.startsWith "Round24" then
        match info with
        | .thmInfo _ => elabCommand (← `(command| #print axioms $(mkIdent name)))
        | .axiomInfo _ =>
          unless info.isUnsafe || name.isInternal do
            throwError "Unexpected declaration in {modName}: {name}"
        | _ => pure ()
