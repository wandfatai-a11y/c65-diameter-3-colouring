import SmallDiameterColoring.C65GainChooseColorRAM20
import SmallDiameterColoring.C65GainSampleChild21
import SmallDiameterColoring.C65OrdinaryControlLink20

namespace SmallDiameterColoring.D3C65.Gain.Control21
open SIM14 SIM14.Catalog20 Physical19 Physical20
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def gainChooseTail21 : Program := quotientQueryExtra20++externalExtra20++externalScanExtra20++
  quotientCellExtra20++quotientTablesExtra20++unaryScanExtra20++quotientDomainExtra20++atomsExtra20++
  quotientDomainsExtra20++mergeExtra20++ordinaryEmbeddingExtra20++ordinaryQuotientExtra20++
  gainB1Extra20++gainOtherChildrenExtra20++gainChooseExtra20

theorem gain_choose_terminal_prefix21 : gainChooseProgram20=gainFinalProgram20++gainChooseTail21 := by
  simp only [gainChooseProgram20,gainOtherChildrenProgram20,gainB1Program20,ordinaryQuotientProgram20,
    ordinaryEmbeddingProgram20,mergeProgram20,quotientDomainsProgram20,atomsProgram20,quotientDomainProgram20,
    unaryScanProgram20,quotientTablesProgram20,quotientCellProgram20,externalScanProgram20,externalProgram20,
    quotientQueryProgram20,gainChooseTail21,List.append_assoc]

theorem gain_choose_preserves_terminal21 : PreservesLookup20 gainFinalProgram20 gainChooseProgram20 := by
  rw [gain_choose_terminal_prefix21]
  exact append_preserves_lookup20 _ _

/-- Appending the four explicit sample procedures makes the shared pin/closure
entry callable without reimplementing either child semantics or memory model. -/
theorem sample_gain_lookup_preservation21 (P : Program)
    (base:PreservesLookup20 gainFinalProgram20 P)
    (h16:lookup P 16=some SIM14.Propagation.assignedBody)
    (h250:lookup P 250=some SIM14.Family15.queryBody)
    (h255:lookup P 255=some SIM14.Family15.pinBody)
    (h13005:lookup P 13005=some sampleGainBody21) :
    PreservesLookup20 sampleGainProgram21 P := by
  intro label body found
  unfold sampleGainProgram21 at found
  unfold lookup at found
  rw [List.find?_append] at found
  cases original:gainFinalProgram20.find? (fun entry=>entry.1==label) with
  | some entry =>
    have first:lookup gainFinalProgram20 label=some body := by simpa [lookup,original] using found
    exact base label body first
  | none =>
    have last:lookup sampleGainEntries21 label=some body := by simpa [lookup,original] using found
    have keys:=OrdinaryControl20.lookup_key_mem20 sampleGainEntries21 label body last
    change label∈[16,250,255,13005] at keys
    simp only [List.mem_cons,List.not_mem_nil,or_false] at keys
    rcases keys with rfl|rfl|rfl|rfl
    · have eq:SIM14.Propagation.assignedBody=body:=Option.some.inj (by simpa [lookup,sampleGainEntries21] using last)
      rw [←eq];exact h16
    · have eq:SIM14.Family15.queryBody=body:=Option.some.inj (by simpa [lookup,sampleGainEntries21] using last)
      rw [←eq];exact h250
    · have eq:SIM14.Family15.pinBody=body:=Option.some.inj (by simpa [lookup,sampleGainEntries21] using last)
      rw [←eq];exact h255
    · have eq:sampleGainBody21=body:=Option.some.inj (by simpa [lookup,sampleGainEntries21] using last)
      rw [←eq];exact h13005

theorem gain_choose_sample_preservation21 :
    PreservesLookup20 sampleGainProgram21 (gainChooseProgram20++sampleGainEntries21) := by
  apply sample_gain_lookup_preservation21 _ _ rfl rfl rfl rfl
  intro label body found
  exact append_preserves_lookup20 gainChooseProgram20 sampleGainEntries21 label body
    (gain_choose_preserves_terminal21 label body found)

end SmallDiameterColoring.D3C65.Gain.Control21
