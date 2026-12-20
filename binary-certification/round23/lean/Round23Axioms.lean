import Round23Statements
import Round23ArithmeticControl
import Round23ArithmeticInput
import Round23MemoryTest

open Lean Elab Command

-- Enumerate the actual environment after elaboration, including private
-- theorems, and issue the kernel dependency report for every extension theorem.
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.header.moduleNames[idx.toNat]!
      if moduleName.toString.startsWith "Round23" then
        match info with
        | .thmInfo _ => elabCommand (← `(command| #print axioms $(mkIdent name)))
        | .axiomInfo _ =>
          -- Code generation can export internal worker declarations in this
          -- representation. The file audit separately bans axiom commands.
          unless info.isUnsafe || name.isInternal do
            throwError "Unexpected non-internal axiom in {moduleName}: {name}"
        | _ => pure ()
