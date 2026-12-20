import Round26Output
import Round26HeapBound
import Round24Emit

namespace SmallDiameterColoring.SIM26

open SIM14 CommonMemory14 HeapControl14 SIM16.BinaryInput

private def outputROM := compile emitAnswer

private def outputTestMachine := finiteMachine outputROM

private def outputBanks (value : Value) : Banks → List Bool :=
  let init := initialize15 [] (binaryTree value)
  fun i =>
    if i = bank 2 then wireHeap init.memory
    else if i = bank 3 then List.replicate init.memory.length false
    else if i = bank 5 then List.replicate init.root false
    else []

private def stabilize (cfg : outputTestMachine.Cfg) : outputTestMachine.Cfg :=
  let saved := Array.ofFn (n := 96) cfg.stk
  { cfg with stk := fun i => saved[i.val]?.getD [] }

private def evalOutputMachine : Nat → Nat → outputTestMachine.Cfg →
    Nat × Bool × List Bool × List Bool
  | 0, elapsed, cfg => (elapsed,false,cfg.stk (bank 1),cfg.stk (bank 8))
  | fuel+1, elapsed, cfg =>
    match outputTestMachine.step cfg with
    | none => (elapsed,true,cfg.stk (bank 1),cfg.stk (bank 8))
    | some next => evalOutputMachine fuel (elapsed+1) (stabilize next)

private def evalOutputTable (fuel : Nat) (banks : Banks → List Bool) :
    Nat × Bool × List Bool × List Bool := Id.run do
  let mut state : TestState := ⟨outputROM.start,Array.ofFn banks⟩
  for i in [0:fuel] do
    match tableStep outputROM state with
    | none => return (i,true,state.tapes[1]?.getD [],state.tapes[8]?.getD [])
    | some next => state := next
  return (fuel,false,state.tapes[1]?.getD [],state.tapes[8]?.getD [])

private def outputTrials : List (String × Value × List Bool × Bool) :=
  [("reject", SIM24.Emit.answerValue none, SIM24.Emit.emitted none, false),
   ("empty", SIM24.Emit.answerValue (some []), SIM24.Emit.emitted (some []), false),
   ("all-colors", SIM24.Emit.answerValue (some [2,0,1,2]),
      SIM24.Emit.emitted (some [2,0,1,2]), false),
   ("illegal-color", SIM24.Emit.answerValue (some [3]), [], true),
   ("missing-tag", .nat 0, [], true)]

def runEmissionTrials : IO Unit := do
  IO.println "case	steps	output	fault	matched-fintm2"
  for (id, value, expected, fault) in outputTrials do
    let banks := outputBanks value
    let start : outputTestMachine.Cfg := ⟨some outputTestMachine.main,none,banks⟩
    let table := evalOutputTable 2000000 banks
    let machine := evalOutputMachine (table.1+2) 0 start
    let (steps, halted, out, err) := machine
    let (romSteps, romHalted, romOut, romErr) := table
    let agreed := romSteps + 1 == steps && romHalted == halted && romOut == out && romErr == err
    IO.println (String.intercalate "\t"
      [id,toString steps,toString romSteps,toString out,toString (!err.isEmpty),toString agreed])
    unless halted && out == expected && (!err.isEmpty) == fault && agreed do
      throw (IO.userError ("emitter test failed: " ++ id))

end SmallDiameterColoring.SIM26

def main : IO Unit := SmallDiameterColoring.SIM26.runEmissionTrials



