import SmallDiameterColoring.C65GainMacroClosedSource21
import SmallDiameterColoring.C65GainMacroPostCosts21
import SmallDiameterColoring.C65GainSamplingVisits21
import SmallDiameterColoring.C65GainGlobalWork18

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 Physical19 Physical20 SamplingRAM21 SamplingRAM20 Parameters18 Solver18
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- Keep the complete forest before taking its exits. This equality counts
rejected roots and internal nodes, which cannot be recovered from exits alone. -/
theorem macro_forest_visits_source21 {n : Nat} (s : Flat19 n)
    (large : largeCheck18 (mu s.domains)=true) :
    (macroForest21 s large).map Controller18.forestVisits18=
      (Phase18.gainForest18 (decode19 s)).map Phase18.forestVisits18 := by
  have largeK : largeCheck18 (mu (encodedState (decode19 (canonicalFlat21 s))))=true := by
    rw [canonical_macro_measure21]
    exact large
  have source:=gain_sample_article_source21 (canonicalFlat21 s) (canonical_macro_domains21 s) largeK
  dsimp only at source
  have ms : mu (encodedState (decode19 s))=mu s.domains := by
    rw [encodedState_measure,←gain_domain_measure21]
  simp only [canonical_flat_source21,ms] at source
  have mapped:=congrArg (Option.map Phase18.forestVisits18) source
  unfold macroForest21
  rw [gain_shadow_graph_source20]
  simpa only [Option.map_map,Function.comp_def,decode_gain_forest_visits21,
    SamplingCost19.forestAddresses19,Controller18.forestVisits18] using mapped

theorem macro_physical_visits_source21 {n : Nat} (s : Flat19 n)
    (large : largeCheck18 (mu s.domains)=true) :
    macroPhysicalVisits21 (macroForest21 s large)=
      ((Phase18.gainForest18 (decode19 s)).map Phase18.forestVisits18).getD 0 := by
  exact congrArg (fun value : Option Nat=>value.getD 0) (macro_forest_visits_source21 s large)

/-- The source event counter pays for the entire physical forest, including
unsuccessful candidates; the hypothesis selects exactly the executed macro. -/
theorem macro_visits_direct_events21 {n : Nat} (s : Flat19 n)
    (large : largeCheck18 (mu s.domains)=true) (quiet : Phase18.selectRule18 (decode19 s)=none) :
    macroPhysicalVisits21 (macroForest21 s large)+1≤directEvents18 ⟨n,decode19 s⟩+1 := by
  rw [macro_physical_visits_source21 s large]
  have measure : (⟨n,decode19 s⟩ : Problem18).measure=mu s.domains :=
    (gain_domain_measure21 s).symm
  simp only [directEvents18,measure,large,ite_true,quiet]
  cases forest : Phase18.gainForest18 (decode19 s) <;> simp only [forest,Option.map,Option.getD] <;> omega

end SmallDiameterColoring.D3C65.Gain.Control21
