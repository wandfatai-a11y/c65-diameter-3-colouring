import SmallDiameterColoring.C65OrdinaryControlMacro20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec SIM14 SIM14.Propagation SIM14.Family15 SIM14.Catalog20
open Solver18 Parameters18 SamplingRAM20 Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def controlMacroEntries20 : Program := [(9880,macroBody20)]
def controlMacroProgram20 : Program :=
  wholeProgram20++parameterProgram20++exitsEntries20++packEntries20++controlMacroEntries20

theorem control_macro_whole_preserved20 : PreservesLookup20 wholeProgram20 controlMacroProgram20 := by
  intro label body h
  exact append_preserves_lookup20 wholeProgram20
    (parameterProgram20++exitsEntries20++packEntries20++controlMacroEntries20) label body h

theorem control_macro_code20 : MacroCode20 controlMacroProgram20 := by
  have hd : PreservesLookup20 D2Program15.d2Program15 controlMacroProgram20 := by
    intro label body h
    exact control_macro_whole_preserved20 label body (whole_d2_preserved20 label body h)
  have hr : PreservesLookup20 rulesProgram15 controlMacroProgram20 := by
    intro label body h
    exact control_macro_whole_preserved20 label body (whole_grow_code20.rules label body h)
  constructor
  · repeat' constructor
    all_goals first | rfl | exact hd | exact hr
  all_goals rfl

theorem macro_closed_execution20 (p : Problem18) (canonical : Ordinary19.Canonical19 p)
    (large : largeCheck18 p.measure=true) :
    BoundedRun controlMacroProgram20 [edgesVal p.graph,stateVal p.state,.nat p.vertices] macroBody20
      (macroBranchesVal20 p) (macroTime20 controlMacroProgram20 p large) :=
  macro_execution20 controlMacroProgram20 control_macro_code20 p canonical large

end SmallDiameterColoring.D3C65.OrdinaryControl20
