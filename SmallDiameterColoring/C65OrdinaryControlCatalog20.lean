import SmallDiameterColoring.C65OrdinaryControlBaseCatalog20
import SmallDiameterColoring.C65OrdinaryControlSolve20
import SmallDiameterColoring.C65OrdinaryControlExpansion20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Solver18 Ordinary19 SamplingRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def ordinaryControlEntries20 : Program :=nativePrelimEntries20++controlExpansionEntries20++returnedEntries20++controllerEntries20

def ordinaryControlProgram20 : Program :=controlBase20++ordinaryControlEntries20

theorem ordinary_control_base_preserved20 : PreservesLookup20 controlBase20 ordinaryControlProgram20 :=
  append_preserves_lookup20 _ _

theorem ordinary_control_whole_preserved20 : PreservesLookup20 wholeProgram20 ordinaryControlProgram20 :=by
  intro label body h
  exact ordinary_control_base_preserved20 label body (base_whole_preserved20 label body h)

theorem ordinary_control_leaf_preserved20 : PreservesLookup20 Ordinary20.leafOutputProgram20 ordinaryControlProgram20 :=by
  intro label body h
  exact ordinary_control_base_preserved20 label body (base_leaf_preserved20 label body h)

theorem ordinary_control_frame_preserved20 : PreservesLookup20 Reconstruction20.reconstructionProgram20 ordinaryControlProgram20 :=by
  intro label body h
  exact ordinary_control_base_preserved20 label body (base_reconstruction_preserved20 label body h)

theorem ordinary_control_whole_code20 : WholeCode20 ordinaryControlProgram20 :=by
  have hd:PreservesLookup20 D2Program15.d2Program15 ordinaryControlProgram20 :=by
    intro label body h
    exact ordinary_control_whole_preserved20 label body (whole_d2_preserved20 label body h)
  have hr:PreservesLookup20 rulesProgram15 ordinaryControlProgram20 :=by
    intro label body h
    exact ordinary_control_whole_preserved20 label body (whole_grow_code20.rules label body h)
  repeat' constructor
  all_goals first | rfl | exact hd | exact hr

theorem ordinary_control_macro_code20 : MacroCode20 ordinaryControlProgram20 :=by
  constructor
  · exact ordinary_control_whole_code20
  all_goals rfl

theorem ordinary_control_preliminary_code20 : NativePreliminaryCode20 ordinaryControlProgram20 :=by
  constructor
  · intro label body h
    exact ordinary_control_base_preserved20 label body (base_preliminary_preserved20 label body h)
  · intro label body h
    exact ordinary_control_base_preserved20 label body (base_quotient_preserved20 label body h)
  all_goals rfl

theorem ordinary_control_expansion_code20 : ExpansionCode20 ordinaryControlProgram20 :=by
  constructor
  · exact ordinary_control_macro_code20
  · exact ordinary_control_preliminary_code20
  all_goals rfl

theorem ordinary_control_recursion_code20 : RecursionCode20 ordinaryControlProgram20 expansionBody20 :=by
  constructor
  · exact ordinary_control_leaf_preserved20
  · exact ordinary_control_frame_preserved20
  all_goals rfl

/-- Closed, end-to-end operational derivation of the concrete ordinary recursive
solver, including the actual node dispatcher, all attempted macro trees,
ordered child search, finite frames, quotient reconstruction and terminal SAT. -/
theorem solve_fuel_closed_execution20 (fuel : Nat) (p : Problem18) (hp:Admissible18 p) (hc:Canonical19 p) :
    BoundedRun ordinaryControlProgram20
      [edgesVal p.graph,stateVal p.state,.nat p.vertices,.nat fuel] solveBody20
      (answerVal20 (solveFuel18 fuel p))
      (solvePrice20 ordinaryControlProgram20 (nodeTariff20 ordinaryControlProgram20) fuel p) :=
  solve_source_execution20 ordinaryControlProgram20 expansionBody20 ordinary_control_recursion_code20
    (nodeTariff20 ordinaryControlProgram20)
    (fun p canonical=>expansion_execution20 ordinaryControlProgram20 ordinary_control_expansion_code20 p canonical)
    fuel p hp hc

end SmallDiameterColoring.D3C65.OrdinaryControl20
