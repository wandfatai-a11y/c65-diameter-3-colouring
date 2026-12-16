import SmallDiameterColoring.C65GainPreliminaryDispatcher21
import SmallDiameterColoring.C65GainMacroExecution21
import SmallDiameterColoring.C65GainLeafFind21
import SmallDiameterColoring.C65GainControlFrames21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 Physical19 Physical20 Physical21 Phase18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open OrdinaryControl20 Ordinary20
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def gainNodeBody21 : Expr := .letE (.call 15 [.var 1,.var 0])
  (.letE (.call 9341 [.var 0])
    (.ite (.var 0)
      (.letE (.call 14004 [.var 2,.var 3,.var 4])
        (.ite (.isnil (.var 0)) (.call 13113 [.var 3,.var 4,.var 5]) (.var 0))) .nil))

def gainNodeEntries21 : Program := [(13100,gainNodeBody21)]
def gainNodeCore21 : Program := macroEntryProgram21++preliminaryDispatcherProgram21++gainLeafProgram21++gainFrameProgram21
def gainNodeProgram21 : Program := gainNodeCore21++gainNodeEntries21

theorem node_preserves_macro21 : PreservesLookup20 macroEntryProgram21 gainNodeProgram21 :=by
  intro label body found
  have h:=append_preserves_lookup20 macroEntryProgram21
    (preliminaryDispatcherProgram21++gainLeafProgram21++gainFrameProgram21++gainNodeEntries21) label body found
  simpa only [gainNodeProgram21,gainNodeCore21,List.append_assoc] using h

private theorem node_preliminary_chunk_0_21 (label : Nat) (member : label∈[11020, 11021, 11022, 11023, 11024, 11025, 11026, 11027]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_1_21 (label : Nat) (member : label∈[11028, 11029, 11043, 11044, 9802, 9803, 9804, 9805]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_2_21 (label : Nat) (member : label∈[9806, 11040, 11041, 11042, 11045, 11046, 11047, 9000]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_3_21 (label : Nat) (member : label∈[9001, 9002, 9003, 9004, 9005, 9006, 9007, 9008]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_4_21 (label : Nat) (member : label∈[9600, 9601, 9602, 9603, 9604, 9605, 9606, 9607]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_5_21 (label : Nat) (member : label∈[160, 161, 162, 163, 164, 165, 166, 167]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_6_21 (label : Nat) (member : label∈[168, 169, 170, 171, 172, 174, 175, 176]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_7_21 (label : Nat) (member : label∈[177, 178, 179, 180, 181, 182, 183, 184]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_8_21 (label : Nat) (member : label∈[185, 186, 187, 9610, 9611, 9612, 9613, 9614]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_9_21 (label : Nat) (member : label∈[9615, 9616, 9620, 9621, 9622, 9623, 9624, 9627]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_10_21 (label : Nat) (member : label∈[9628, 9629, 9630, 9631, 9632, 9633, 9634, 9635]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_11_21 (label : Nat) (member : label∈[9636, 9637, 9638, 9639, 9640, 9641, 9642, 9643]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_12_21 (label : Nat) (member : label∈[9644, 9645, 9646, 9647, 9648, 9649, 9650, 9651]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_13_21 (label : Nat) (member : label∈[9652, 9653, 9654, 9655, 9656, 9657, 0, 1]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_14_21 (label : Nat) (member : label∈[2, 3, 4, 5, 7, 8, 9, 100]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_15_21 (label : Nat) (member : label∈[101, 105, 150, 151, 152, 153, 10, 11]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_16_21 (label : Nat) (member : label∈[12, 13, 14, 16, 17, 18, 19, 154]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_17_21 (label : Nat) (member : label∈[155, 156, 157, 158, 20, 21, 22, 23]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_18_21 (label : Nat) (member : label∈[24, 25, 26, 27, 28, 29, 30, 31]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_19_21 (label : Nat) (member : label∈[32, 33, 34, 35, 36, 37, 38, 39]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_20_21 (label : Nat) (member : label∈[40, 41, 42, 9300, 9301, 9302, 9303, 9304]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_21_21 (label : Nat) (member : label∈[9305, 9306, 9309, 9310, 9311, 9312, 287, 9313]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_22_21 (label : Nat) (member : label∈[9314, 9315, 9316, 9317, 9318, 9319, 9320, 9321]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_23_21 (label : Nat) (member : label∈[9326, 9327, 9322, 9323, 9324, 9325, 9328, 11000]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_24_21 (label : Nat) (member : label∈[11001, 11002, 11003, 11004, 11005, 11006, 11007, 11008]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_25_21 (label : Nat) (member : label∈[11009, 11050, 15, 104, 9333, 9334, 9338, 9339]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_26_21 (label : Nat) (member : label∈[11051, 14000, 14001, 14002, 14003, 15000, 15001, 15002]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_preliminary_chunk_27_21 (label : Nat) (member : label∈[15003, 15004, 15005, 15006, 14004]) :
    lookup gainNodeProgram21 label=lookup preliminaryDispatcherProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  all_goals rfl

theorem node_preserves_preliminary21 : PreservesLookup20 preliminaryDispatcherProgram21 gainNodeProgram21 := by
  apply preserve_of_keys20
  intro label member
  have keys:=List.mem_dedup.mpr member
  change label∈([11020, 11021, 11022, 11023, 11024, 11025, 11026, 11027]++[11028, 11029, 11043, 11044, 9802, 9803, 9804, 9805]++[9806, 11040, 11041, 11042, 11045, 11046, 11047, 9000]++[9001, 9002, 9003, 9004, 9005, 9006, 9007, 9008]++[9600, 9601, 9602, 9603, 9604, 9605, 9606, 9607]++[160, 161, 162, 163, 164, 165, 166, 167]++[168, 169, 170, 171, 172, 174, 175, 176]++[177, 178, 179, 180, 181, 182, 183, 184]++[185, 186, 187, 9610, 9611, 9612, 9613, 9614]++[9615, 9616, 9620, 9621, 9622, 9623, 9624, 9627]++[9628, 9629, 9630, 9631, 9632, 9633, 9634, 9635]++[9636, 9637, 9638, 9639, 9640, 9641, 9642, 9643]++[9644, 9645, 9646, 9647, 9648, 9649, 9650, 9651]++[9652, 9653, 9654, 9655, 9656, 9657, 0, 1]++[2, 3, 4, 5, 7, 8, 9, 100]++[101, 105, 150, 151, 152, 153, 10, 11]++[12, 13, 14, 16, 17, 18, 19, 154]++[155, 156, 157, 158, 20, 21, 22, 23]++[24, 25, 26, 27, 28, 29, 30, 31]++[32, 33, 34, 35, 36, 37, 38, 39]++[40, 41, 42, 9300, 9301, 9302, 9303, 9304]++[9305, 9306, 9309, 9310, 9311, 9312, 287, 9313]++[9314, 9315, 9316, 9317, 9318, 9319, 9320, 9321]++[9326, 9327, 9322, 9323, 9324, 9325, 9328, 11000]++[11001, 11002, 11003, 11004, 11005, 11006, 11007, 11008]++[11009, 11050, 15, 104, 9333, 9334, 9338, 9339]++[11051, 14000, 14001, 14002, 14003, 15000, 15001, 15002]++[15003, 15004, 15005, 15006, 14004]) at keys
  simp only [List.mem_append,or_assoc] at keys
  rcases keys with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27
  · exact node_preliminary_chunk_0_21 label h0
  · exact node_preliminary_chunk_1_21 label h1
  · exact node_preliminary_chunk_2_21 label h2
  · exact node_preliminary_chunk_3_21 label h3
  · exact node_preliminary_chunk_4_21 label h4
  · exact node_preliminary_chunk_5_21 label h5
  · exact node_preliminary_chunk_6_21 label h6
  · exact node_preliminary_chunk_7_21 label h7
  · exact node_preliminary_chunk_8_21 label h8
  · exact node_preliminary_chunk_9_21 label h9
  · exact node_preliminary_chunk_10_21 label h10
  · exact node_preliminary_chunk_11_21 label h11
  · exact node_preliminary_chunk_12_21 label h12
  · exact node_preliminary_chunk_13_21 label h13
  · exact node_preliminary_chunk_14_21 label h14
  · exact node_preliminary_chunk_15_21 label h15
  · exact node_preliminary_chunk_16_21 label h16
  · exact node_preliminary_chunk_17_21 label h17
  · exact node_preliminary_chunk_18_21 label h18
  · exact node_preliminary_chunk_19_21 label h19
  · exact node_preliminary_chunk_20_21 label h20
  · exact node_preliminary_chunk_21_21 label h21
  · exact node_preliminary_chunk_22_21 label h22
  · exact node_preliminary_chunk_23_21 label h23
  · exact node_preliminary_chunk_24_21 label h24
  · exact node_preliminary_chunk_25_21 label h25
  · exact node_preliminary_chunk_26_21 label h26
  · exact node_preliminary_chunk_27_21 label h27

private theorem node_leaf_chunk_0_21 (label : Nat) (member : label∈[3, 9000, 9001, 9002, 9003, 9004, 9005, 7]) :
    lookup gainNodeProgram21 label=lookup gainLeafProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_leaf_chunk_1_21 (label : Nat) (member : label∈[8, 9, 4, 9006, 9007, 9008, 9600, 9601]) :
    lookup gainNodeProgram21 label=lookup gainLeafProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_leaf_chunk_2_21 (label : Nat) (member : label∈[9602, 9603, 9604, 9605, 9606, 9607, 0, 100]) :
    lookup gainNodeProgram21 label=lookup gainLeafProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_leaf_chunk_3_21 (label : Nat) (member : label∈[101, 150, 151, 152, 153, 154, 155, 156]) :
    lookup gainNodeProgram21 label=lookup gainLeafProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_leaf_chunk_4_21 (label : Nat) (member : label∈[157, 158, 160, 161, 162, 163, 164, 165]) :
    lookup gainNodeProgram21 label=lookup gainLeafProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_leaf_chunk_5_21 (label : Nat) (member : label∈[166, 167, 168, 169, 170, 171, 172, 174]) :
    lookup gainNodeProgram21 label=lookup gainLeafProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_leaf_chunk_6_21 (label : Nat) (member : label∈[175, 176, 177, 178, 179, 180, 181, 182]) :
    lookup gainNodeProgram21 label=lookup gainLeafProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_leaf_chunk_7_21 (label : Nat) (member : label∈[183, 184, 185, 186, 187, 10, 11, 12]) :
    lookup gainNodeProgram21 label=lookup gainLeafProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_leaf_chunk_8_21 (label : Nat) (member : label∈[9610, 9611, 9612, 9613, 9614, 9615, 9616, 16]) :
    lookup gainNodeProgram21 label=lookup gainLeafProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_leaf_chunk_9_21 (label : Nat) (member : label∈[250, 255, 13005, 13006, 251, 252, 253, 9400]) :
    lookup gainNodeProgram21 label=lookup gainLeafProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_leaf_chunk_10_21 (label : Nat) (member : label∈[9401, 9402, 13007, 13008, 13009]) :
    lookup gainNodeProgram21 label=lookup gainLeafProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  all_goals rfl

theorem node_preserves_leaf21 : PreservesLookup20 gainLeafProgram21 gainNodeProgram21 := by
  apply preserve_of_keys20
  intro label member
  have keys:=List.mem_dedup.mpr member
  change label∈([3, 9000, 9001, 9002, 9003, 9004, 9005, 7]++[8, 9, 4, 9006, 9007, 9008, 9600, 9601]++[9602, 9603, 9604, 9605, 9606, 9607, 0, 100]++[101, 150, 151, 152, 153, 154, 155, 156]++[157, 158, 160, 161, 162, 163, 164, 165]++[166, 167, 168, 169, 170, 171, 172, 174]++[175, 176, 177, 178, 179, 180, 181, 182]++[183, 184, 185, 186, 187, 10, 11, 12]++[9610, 9611, 9612, 9613, 9614, 9615, 9616, 16]++[250, 255, 13005, 13006, 251, 252, 253, 9400]++[9401, 9402, 13007, 13008, 13009]) at keys
  simp only [List.mem_append,or_assoc] at keys
  rcases keys with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10
  · exact node_leaf_chunk_0_21 label h0
  · exact node_leaf_chunk_1_21 label h1
  · exact node_leaf_chunk_2_21 label h2
  · exact node_leaf_chunk_3_21 label h3
  · exact node_leaf_chunk_4_21 label h4
  · exact node_leaf_chunk_5_21 label h5
  · exact node_leaf_chunk_6_21 label h6
  · exact node_leaf_chunk_7_21 label h7
  · exact node_leaf_chunk_8_21 label h8
  · exact node_leaf_chunk_9_21 label h9
  · exact node_leaf_chunk_10_21 label h10

private theorem node_frames_chunk_0_21 (label : Nat) (member : label∈[0, 1, 2, 3, 4, 5, 7, 8]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_1_21 (label : Nat) (member : label∈[9, 100, 101, 104, 105, 150, 151, 152]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_2_21 (label : Nat) (member : label∈[153, 10, 11, 12, 13, 14, 15, 16]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_3_21 (label : Nat) (member : label∈[17, 18, 19, 154, 155, 156, 157, 158]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_4_21 (label : Nat) (member : label∈[20, 21, 22, 23, 24, 25, 26, 27]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_5_21 (label : Nat) (member : label∈[28, 29, 30, 31, 32, 33, 34, 35]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_6_21 (label : Nat) (member : label∈[36, 37, 38, 39, 40, 41, 42, 102]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_7_21 (label : Nat) (member : label∈[103, 106, 107, 108, 109, 110, 111, 112]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_8_21 (label : Nat) (member : label∈[113, 114, 115, 118, 160, 161, 162, 163]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_9_21 (label : Nat) (member : label∈[164, 165, 166, 167, 168, 169, 170, 171]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_10_21 (label : Nat) (member : label∈[172, 174, 175, 176, 177, 178, 179, 180]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_11_21 (label : Nat) (member : label∈[181, 182, 183, 184, 185, 186, 187, 188]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_12_21 (label : Nat) (member : label∈[189, 190, 191, 192, 193, 250, 251, 252]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_13_21 (label : Nat) (member : label∈[253, 255, 256, 257, 258, 259, 260, 261]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_14_21 (label : Nat) (member : label∈[262, 263, 264, 265, 270, 271, 272, 273]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_15_21 (label : Nat) (member : label∈[274, 275, 276, 277, 278, 279, 280, 281]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_16_21 (label : Nat) (member : label∈[282, 283, 284, 285, 286, 287, 288, 289]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_17_21 (label : Nat) (member : label∈[290, 291, 292, 293, 294, 295, 296, 297]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_18_21 (label : Nat) (member : label∈[298, 300, 301, 302, 303, 304, 305, 306]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_19_21 (label : Nat) (member : label∈[307, 308, 309, 310, 311, 312, 299, 350]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_20_21 (label : Nat) (member : label∈[351, 352, 353, 354, 355, 356, 357, 9400]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_21_21 (label : Nat) (member : label∈[9401, 9402, 9403, 9405, 9800, 9801, 9802, 9803]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_22_21 (label : Nat) (member : label∈[9804, 9805, 9806, 9810, 9811, 9812, 9813, 9814]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_23_21 (label : Nat) (member : label∈[9815, 9816, 9817, 9818, 9819, 9821, 9822, 9823]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_24_21 (label : Nat) (member : label∈[9850, 9851, 9852, 9853, 9854, 13000, 13001, 13002]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rfl

private theorem node_frames_chunk_25_21 (label : Nat) (member : label∈[13003, 13004]) :
    lookup gainNodeProgram21 label=lookup gainFrameProgram21 label := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  all_goals rfl

theorem node_preserves_frames21 : PreservesLookup20 gainFrameProgram21 gainNodeProgram21 := by
  apply preserve_of_keys20
  intro label member
  have keys:=List.mem_dedup.mpr member
  change label∈([0, 1, 2, 3, 4, 5, 7, 8]++[9, 100, 101, 104, 105, 150, 151, 152]++[153, 10, 11, 12, 13, 14, 15, 16]++[17, 18, 19, 154, 155, 156, 157, 158]++[20, 21, 22, 23, 24, 25, 26, 27]++[28, 29, 30, 31, 32, 33, 34, 35]++[36, 37, 38, 39, 40, 41, 42, 102]++[103, 106, 107, 108, 109, 110, 111, 112]++[113, 114, 115, 118, 160, 161, 162, 163]++[164, 165, 166, 167, 168, 169, 170, 171]++[172, 174, 175, 176, 177, 178, 179, 180]++[181, 182, 183, 184, 185, 186, 187, 188]++[189, 190, 191, 192, 193, 250, 251, 252]++[253, 255, 256, 257, 258, 259, 260, 261]++[262, 263, 264, 265, 270, 271, 272, 273]++[274, 275, 276, 277, 278, 279, 280, 281]++[282, 283, 284, 285, 286, 287, 288, 289]++[290, 291, 292, 293, 294, 295, 296, 297]++[298, 300, 301, 302, 303, 304, 305, 306]++[307, 308, 309, 310, 311, 312, 299, 350]++[351, 352, 353, 354, 355, 356, 357, 9400]++[9401, 9402, 9403, 9405, 9800, 9801, 9802, 9803]++[9804, 9805, 9806, 9810, 9811, 9812, 9813, 9814]++[9815, 9816, 9817, 9818, 9819, 9821, 9822, 9823]++[9850, 9851, 9852, 9853, 9854, 13000, 13001, 13002]++[13003, 13004]) at keys
  simp only [List.mem_append,or_assoc] at keys
  rcases keys with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25
  · exact node_frames_chunk_0_21 label h0
  · exact node_frames_chunk_1_21 label h1
  · exact node_frames_chunk_2_21 label h2
  · exact node_frames_chunk_3_21 label h3
  · exact node_frames_chunk_4_21 label h4
  · exact node_frames_chunk_5_21 label h5
  · exact node_frames_chunk_6_21 label h6
  · exact node_frames_chunk_7_21 label h7
  · exact node_frames_chunk_8_21 label h8
  · exact node_frames_chunk_9_21 label h9
  · exact node_frames_chunk_10_21 label h10
  · exact node_frames_chunk_11_21 label h11
  · exact node_frames_chunk_12_21 label h12
  · exact node_frames_chunk_13_21 label h13
  · exact node_frames_chunk_14_21 label h14
  · exact node_frames_chunk_15_21 label h15
  · exact node_frames_chunk_16_21 label h16
  · exact node_frames_chunk_17_21 label h17
  · exact node_frames_chunk_18_21 label h18
  · exact node_frames_chunk_19_21 label h19
  · exact node_frames_chunk_20_21 label h20
  · exact node_frames_chunk_21_21 label h21
  · exact node_frames_chunk_22_21 label h22
  · exact node_frames_chunk_23_21 label h23
  · exact node_frames_chunk_24_21 label h24
  · exact node_frames_chunk_25_21 label h25

end SmallDiameterColoring.D3C65.Gain.Control21
