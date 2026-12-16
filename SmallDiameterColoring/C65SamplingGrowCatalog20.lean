import SmallDiameterColoring.C65SamplingGrow20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19 Catalog20
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def growEntries20 : Program := [(9493,growBody20)]
def growProgram20 : Program := selectProgram20++guardEntries20++growEntries20

theorem grow_d2_preserved20 : PreservesLookup20 D2Program15.d2Program15 growProgram20 := by
  intro label body h
  have a:=h
  have b:=append_preserves_lookup20 D2Program15.d2Program15 samplingEntries20 label body a
  have c:=append_preserves_lookup20 samplingProgram20 rowEntries20 label body b
  have d:=append_preserves_lookup20 rowProgram20 trimEntries20 label body c
  have e:=append_preserves_lookup20 trimProgram20 markEntries20 label body d
  have f:=append_preserves_lookup20 markProgram20 familyEntries20 label body e
  have g:=append_preserves_lookup20 familyProgram20 liveEntries20 label body f
  have i:=append_preserves_lookup20 liveProgram20 pivotEntries20 label body g
  have j:=append_preserves_lookup20 pivotProgram20 targetsEntries20 label body i
  have k:=append_preserves_lookup20 (pivotProgram20++targetsEntries20) Ordinary20.colorProgram20 label body j
  have l:=append_preserves_lookup20 (pivotProgram20++targetsEntries20++Ordinary20.colorProgram20) selectEntries20 label body k
  have m:=append_preserves_lookup20 selectProgram20 guardEntries20 label body l
  exact append_preserves_lookup20 (selectProgram20++guardEntries20) growEntries20 label body m

theorem grow_rules_preserved20 : PreservesLookup20 rulesProgram15 growProgram20 := by
  intro label body h
  exact grow_d2_preserved20 label body (rules_lookup_d2_20 label body h)

theorem grow_select_code20 : SelectCode20 growProgram20 := by
  constructor
  · constructor <;> rfl
  · constructor <;> rfl
  all_goals rfl

theorem grow_code20 : GrowCode20 growProgram20 := by
  constructor
  · exact grow_select_code20
  · exact grow_rules_preserved20
  all_goals rfl

theorem grow_closed_eval20 {n : Nat} (G : EGraph n) (initial : State n) (hi:initial.length≤3*n)
    (he:G.edges.length≤n*n) (rows : List (Route n×Nat)) (fuel:Nat) (hf:fuel≤n+1)
    (current : State n) (hc:current.length≤3*n) (restricted:Restricts (sem current) (sem initial)) :
    BoundedRun growProgram20 [edgesVal G,stateVal initial,stateVal current,rowsVal20 rows,.nat n,.nat fuel] growBody20
      (treeVal20 (growC19 G initial rows fuel current).1)
      (growFactor20 growProgram20 n*(growC19 G initial rows fuel current).2) :=
  grow_eval20 growProgram20 grow_code20 G initial hi he rows fuel hf current hc restricted

end SmallDiameterColoring.D3C65.SamplingRAM20
