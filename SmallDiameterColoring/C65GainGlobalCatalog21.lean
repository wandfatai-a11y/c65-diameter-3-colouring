import SmallDiameterColoring.C65GainNode21
import SmallDiameterColoring.C65GainArticlePrograms21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open Physical19 Physical20 Physical21 Solver18 SamplingRAM20
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- One finite catalog for input closure, generalized selection, Gain sampling,
all recursive calls, finite reconstruction frames and the article entry. -/
def gainControlProgram21 : Program := gainNodeProgram21++gainControllerEntries21++gainArticleEntries21

theorem gain_control_node_preservation21 : PreservesLookup20 gainNodeProgram21 gainControlProgram21 := by
  intro label body found
  simpa only [gainControlProgram21,List.append_assoc] using
    append_preserves_lookup20 gainNodeProgram21 (gainControllerEntries21++gainArticleEntries21) label body found

theorem gain_control_leaf_preservation21 : PreservesLookup20 gainLeafProgram21 gainControlProgram21 := by
  intro label body found
  exact gain_control_node_preservation21 label body (node_preserves_leaf21 label body found)

theorem gain_control_frame_preservation21 : PreservesLookup20 gainFrameProgram21 gainControlProgram21 := by
  intro label body found
  exact gain_control_node_preservation21 label body (node_preserves_frames21 label body found)

theorem gain_control_recursion_code21 : GainRecursionCode21 gainControlProgram21 gainNodeBody21 := by
  constructor
  · exact gain_control_leaf_preservation21
  · exact gain_control_frame_preservation21
  · exact gain_control_frame_preservation21 13004 applyGainFrameBody21 rfl
  · exact gain_control_node_preservation21 13100 gainNodeBody21 rfl
  · rfl
  · rfl
  · rfl
  · exact gain_control_leaf_preservation21 13008 gainLeafBody21 rfl

theorem gain_control_closure_preservation21 : PreservesLookup20 completeClosureProgram19 gainControlProgram21 := by
  intro label body found
  have shadow:lookup shadowProgram20 label=some body := by
    have first:=append_preserves_lookup20 completeClosureProgram19
      ([(9600,witnessBody20),(9601,findMatchingBody20),(9602,preferredBody20),(9603,adjacencyBody20)]++shadowExtra20)
      label body found
    simpa only [shadowProgram20,supportProgram20,List.append_assoc] using first
  exact gain_control_node_preservation21 label body
    (node_preserves_macro21 label body (macro_entry_shadow_preservation21 label body shadow))

theorem gain_control_mu_scan_lookup21 : lookup gainControlProgram21 14=some muScanBody :=
  gain_control_node_preservation21 14 muScanBody rfl

theorem gain_control_mu_lookup21 : lookup gainControlProgram21 15=some muBody :=
  gain_control_node_preservation21 15 muBody rfl

/-- The dispatcher in the actual whole-program catalog. This theorem has no
execution provider: it transports the constructed closed node derivation. -/
theorem gain_control_node_execution21 {n : Nat} (s : Flat19 n) (cap : CanonicalFlat21 s) :
    ∃out,BoundedRun gainControlProgram21 [.nat n,stateVal s.domains,pairsVal s.tables]
      gainNodeBody21 (preliminaryOptionVal21 out) ((gainControlProgram21.length+1)*gainNodeFee21 s) ∧
      ExpansionRep21 s out := by
  obtain ⟨out,⟨t,ev,paid⟩,rep⟩:=gain_node_execution21 s cap
  obtain ⟨u,ev',paid'⟩:=eval_transport20 gain_control_node_preservation21 ev
  exact ⟨out,⟨u,ev',paid'.trans (Nat.mul_le_mul_left (gainControlProgram21.length+1) paid)⟩,rep⟩

end SmallDiameterColoring.D3C65.Gain.Control21
