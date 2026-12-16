import SmallDiameterColoring.C65SamplingWhole20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19 Catalog20
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def wholeEntries20 : Program :=[(9497,sampleForestBody20)]
def wholeProgram20 : Program :=chooseProgram20++growProgram20++forestEntries20++wholeEntries20

def wholeExtras20 : Program :=samplingEntries20++rowEntries20++arithmeticEntries20++weightEntries20++
  GeometryRAM20.geometryEntries20++preparationEntries20++trimEntries20++markEntries20++familyEntries20++
  seedFamilyEntries20++seedEntries20++chooseEntries20++growProgram20++forestEntries20++wholeEntries20

theorem whole_program_prefix20 : wholeProgram20=D2Program15.d2Program15++wholeExtras20 := by
  simp only [wholeProgram20,wholeExtras20,chooseProgram20,seedFamilyProgram20,preparationProgram20,
    weightProgram20,arithmeticProgram20,rowProgram20,samplingProgram20,List.append_assoc]

theorem whole_d2_preserved20 : PreservesLookup20 D2Program15.d2Program15 wholeProgram20 := by
  rw [whole_program_prefix20]
  exact append_preserves_lookup20 _ _

theorem whole_family_code20 : SeedFamilyCode20 wholeProgram20 := by
  constructor
  · constructor
    · constructor
      · constructor <;> rfl
      all_goals rfl
    all_goals rfl
  · constructor <;> rfl
  all_goals rfl

theorem whole_choose_code20 : ChooseCode20 wholeProgram20 := by
  constructor
  · exact whole_family_code20
  all_goals rfl

theorem whole_select_code20 : SelectCode20 wholeProgram20 := by
  constructor
  · constructor <;> rfl
  · constructor <;> rfl
  all_goals rfl

theorem whole_grow_code20 : GrowCode20 wholeProgram20 := by
  constructor
  · exact whole_select_code20
  · intro label body h
    exact whole_d2_preserved20 label body (rules_lookup_d2_20 label body h)
  all_goals rfl

theorem whole_code20 : WholeCode20 wholeProgram20 := by
  constructor
  · exact whole_choose_code20
  · exact whole_grow_code20
  · exact whole_d2_preserved20
  all_goals rfl

/-- Entire ordinary sampling macro: all seeds, discarded attempts, guesses, pins and recursive trees. -/
theorem sample_forest_closed_eval20 {n p : Nat} (G : EGraph n) (initial : State n)
    (hi:initial.length≤3*n) (he:G.edges.length≤n*n) (hp:0<p) (j : Nat) :
    BoundedRun wholeProgram20 [edgesVal G,stateVal initial,.nat n,.nat p,.nat j] sampleForestBody20
      (optionEnc20 (fun trees=>listVal (trees.map treeVal20)) (sampleForestC19 G initial hp j).1)
      (wholeFactor20 wholeProgram20 n initial.length G.edges.length p j*(sampleForestC20 G initial hp j).2) :=
  whole_eval20 wholeProgram20 whole_code20 G initial hi he hp j

end SmallDiameterColoring.D3C65.SamplingRAM20
