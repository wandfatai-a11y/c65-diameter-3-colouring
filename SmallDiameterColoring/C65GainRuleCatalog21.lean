import SmallDiameterColoring.C65GainClassFinder21
import SmallDiameterColoring.C65GainPathFinderCosts21
import SmallDiameterColoring.C65OrdinaryControlLink20

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Parameters18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open OrdinaryControl20
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000


def selectClassStage21 : Expr := classRuleStage21 (.call 11046 [.var 2,.var 3,.var 4,.var 6])
def selectPathStage21 : Expr := vertexRuleStage21 (.call 11009 [.var 1,.var 2,.var 3,.var 5]) selectClassStage21 1
def selectRuleBody21 : Expr := vertexRuleStage21 (.call 9650 [.var 0,.var 1,.var 2,.var 3]) selectPathStage21 0
def selectRuleEntries21 : Program := [(11050,selectRuleBody21)]
def selectRuleProgram21 : Program := classFindProgram21++pathFindProgram21++selectRuleEntries21

theorem selector_preserves_class21 : PreservesLookup20 classFindProgram21 selectRuleProgram21 := by
  intro label body found
  have h:=append_preserves_lookup20 classFindProgram21 (pathFindProgram21++selectRuleEntries21) label body found
  simpa only [selectRuleProgram21,List.append_assoc] using h

theorem selector_preserves_path21 : PreservesLookup20 pathFindProgram21 selectRuleProgram21 := by
  apply preserve_of_keys20
  change ∀label∈[0,3,9000,9001,9002,9003,9004,9005,7,8,9,100,101,4,9006,9007,9008,9600,9601,9602,9603,9604,9605,9606,9607,0,100,101,150,151,152,153,154,155,156,157,158,160,161,162,163,164,165,166,167,168,169,170,171,172,174,175,176,177,178,179,180,181,182,183,184,185,186,187,10,11,12,9610,9611,9612,9613,9614,9615,9616,9620,9621,9622,9623,9624,9627,9628,9629,9630,9631,9632,9633,9634,9635,9636,9637,9638,9639,9640,9641,9642,9643,9644,9645,1,2,5,13,9646,9647,14,16,20,21,22,23,24,9648,9649,9650,9651,9652,287,9653,9654,9655,9656,9657,0,1,2,3,4,5,7,8,9,100,101,104,105,150,151,152,153,10,11,12,13,14,15,16,17,18,19,154,155,156,157,158,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,9300,9301,9302,9303,9304,9305,9306,9309,9310,9311,9312,287,9313,9314,9315,9316,9317,9318,9319,9320,9321,9326,9327,9322,9323,9324,9325,9328,11000,11001,11002,11003,11004,11005,11006,11007,11008,11009],lookup selectRuleProgram21 label=lookup pathFindProgram21 label
  simp only [List.forall_mem_cons,List.forall_mem_nil,and_true]
  repeat' constructor
  all_goals simp

theorem selector_preserves_b1_21 : PreservesLookup20 gainB1Program20 selectRuleProgram21 := by
  apply preserve_of_keys20
  change ∀label∈[0,3,9000,9001,9002,9003,9004,9005,7,8,9,100,101,4,9006,9007,9008,9600,9601,9602,9603,9604,9605,9606,9607,0,100,101,150,151,152,153,154,155,156,157,158,160,161,162,163,164,165,166,167,168,169,170,171,172,174,175,176,177,178,179,180,181,182,183,184,185,186,187,10,11,12,9610,9611,9612,9613,9614,9615,9616,9620,9621,9622,9623,9624,9627,9628,9629,9630,9631,9632,9633,9634,9635,9636,9637,9638,9639,9640,9641,9642,9643,9644,9645,1,2,5,13,9646,9647,14,16,20,21,22,23,24,9648,9649,9650],lookup selectRuleProgram21 label=lookup gainB1Program20 label
  simp only [List.forall_mem_cons,List.forall_mem_nil,and_true]
  repeat' constructor
  all_goals simp

end SmallDiameterColoring.D3C65.Gain.Physical21
