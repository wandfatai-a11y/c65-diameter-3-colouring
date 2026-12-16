import SmallDiameterColoring.C65GainMacroPrograms21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open SIM14 SIM14.Catalog20 Physical20 SamplingRAM21 Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem macro_entry_post_preservation21 : PreservesLookup20 macroPostProgram21 macroEntryProgram21 := by
  intro label body found
  exact append_preserves_lookup20 _ macroEntryEntries21 label body
    (append_preserves_lookup20 _ parameterProgram20 label body
      (append_preserves_lookup20 _ canonicalDomainsEntries21 label body found))

theorem macro_entry_whole_preservation21 : PreservesLookup20 sampleForestGainProgram21 macroEntryProgram21 := by
  intro label body found
  apply macro_entry_post_preservation21 label body
  exact append_preserves_lookup20 _ macroPostEntries21 label body
    (append_preserves_lookup20 _ packDomainEntries21 label body
      (append_preserves_lookup20 _ SamplingRAM20.exitsEntries20 label body found))

theorem macro_entry_gain_preservation21 : PreservesLookup20 gainChooseProgram20 macroEntryProgram21 := by
  intro label body found
  apply macro_entry_whole_preservation21 label body
  exact whole_gain_forest_preservation21 label body
    (forest_gain_grow_preservation21 label body (grow_gain_code21.select.gain label body found))

theorem gain_choose_atoms_preservation21 : PreservesLookup20 atomsProgram20 gainChooseProgram20 := by
  have equation : gainChooseProgram20=atomsProgram20++(quotientDomainsExtra20++mergeExtra20++
      ordinaryEmbeddingExtra20++ordinaryQuotientExtra20++gainB1Extra20++gainOtherChildrenExtra20++gainChooseExtra20) := by
    simp only [gainChooseProgram20,gainOtherChildrenProgram20,gainB1Program20,
      ordinaryQuotientProgram20,ordinaryEmbeddingProgram20,mergeProgram20,
      quotientDomainsProgram20,List.append_assoc]
  rw [equation]
  exact append_preserves_lookup20 _ _

theorem macro_entry_canonical_preservation21 : PreservesLookup20 canonicalDomainsProgram21 macroEntryProgram21 := by
  intro label body found
  unfold canonicalDomainsProgram21 lookup at found
  rw [List.find?_append] at found
  cases original:atomsProgram20.find? (fun entry=>entry.1==label) with
  | some entry =>
    have first:lookup atomsProgram20 label=some body := by simpa [lookup,original] using found
    exact macro_entry_gain_preservation21 label body (gain_choose_atoms_preservation21 label body first)
  | none =>
    have last:lookup canonicalDomainsEntries21 label=some body := by simpa [lookup,original] using found
    have keys:=OrdinaryControl20.lookup_key_mem20 canonicalDomainsEntries21 label body last
    change label∈[13010,13011,13012] at keys
    simp only [List.mem_cons,List.not_mem_nil,or_false] at keys
    rcases keys with rfl|rfl|rfl
    · have eq:canonicalMemberBody21=body:=Option.some.inj (by simpa [lookup,canonicalDomainsEntries21] using last)
      rw [←eq];rfl
    · have eq:canonicalFilterBody21=body:=Option.some.inj (by simpa [lookup,canonicalDomainsEntries21] using last)
      rw [←eq];rfl
    · have eq:canonicalDomainsBody21=body:=Option.some.inj (by simpa [lookup,canonicalDomainsEntries21] using last)
      rw [←eq];rfl

theorem macro_entry_shadow_preservation21 : PreservesLookup20 shadowProgram20 macroEntryProgram21 := by
  intro label body found
  apply macro_entry_gain_preservation21 label body
  apply gain_choose_preserves_terminal21 label body
  exact append_preserves_lookup20 _ gainFinalExtra20 label body
    (append_preserves_lookup20 _ gainTerminalExtra20 label body
      (append_preserves_lookup20 _ SIM14.SAT.reductionProgram15 label body
        (append_preserves_lookup20 _ [(9607,preferredTotalBody20)] label body found)))

theorem macro_entry_code21 : MacroEntryCode21 macroEntryProgram21 := by
  constructor
  · exact macro_entry_canonical_preservation21
  · exact macro_entry_shadow_preservation21
  · exact macro_entry_whole_preservation21
  · exact macro_entry_post_preservation21
  all_goals rfl

end SmallDiameterColoring.D3C65.Gain.Control21
