import SmallDiameterColoring.C65GainMacroExecution21
import SmallDiameterColoring.C65GainMacroSource21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation Physical19 Physical20 SamplingRAM21 Parameters18
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem canonical_macro_domains21 {n : Nat} (s : Flat19 n) :
    (canonicalFlat21 s).domains=encodedState (decode19 (canonicalFlat21 s)) := by
  rw [canonical_flat_source21]
  exact canonical_domains_source21 s

theorem canonical_macro_measure21 {n : Nat} (s : Flat19 n) :
    mu (encodedState (decode19 (canonicalFlat21 s)))=mu s.domains := by
  rw [encodedState_measure,canonical_flat_source21,←gain_domain_measure21]

theorem macro_forest_source21 {n : Nat} (s : Flat19 n)
    (large : largeCheck18 (mu s.domains)=true) :
    (macroForest21 s large).map (macroNativeBranches21 s)=
      (Phase18.gainForest18 (decode19 s)).map
        (fun trees=>(trees.flatMap Phase18.PhaseTree18.exits).map (NativeBranch21.same ⟨n,decode19 s⟩)) := by
  have largeK : largeCheck18 (mu (encodedState (decode19 (canonicalFlat21 s))))=true := by
    rw [canonical_macro_measure21];exact large
  have source:=gain_sample_article_source21 (canonicalFlat21 s) (canonical_macro_domains21 s) largeK
  dsimp only at source
  have ms : mu (encodedState (decode19 s))=mu s.domains := by
    rw [encodedState_measure,←gain_domain_measure21]
  simp only [canonical_flat_source21,ms] at source
  have mapped:=congrArg (Option.map (fun trees : List (Phase18.PhaseTree18 n)=>
    (trees.flatMap Phase18.PhaseTree18.exits).map (NativeBranch21.same ⟨n,decode19 s⟩))) source
  have graph : shadowGraph20 s=shadowGraph (decode19 s) := gain_shadow_graph_source20 s
  unfold macroForest21
  rw [graph]
  simpa only [Option.map_map,Function.comp_def,decode_gain_forest_exits21,List.map_map,
    macroNativeBranches21,canonicalFlat21,phaseFlat21] using mapped

theorem macro_forest_values_canonical_rep21 {n : Nat} (s : Flat19 n) (cap : CanonicalFlat21 s)
    (large : largeCheck18 (mu s.domains)=true) (trees : List (Controller18.PhaseTree18 n))
    (found : macroForest21 s large=some trees) :
    NativeCanonicalBranchesRep21 (macroNativeBranches21 s trees) (macroTreeValues21 s trees) := by
  have canonicalK : CanonicalFlat21 (canonicalFlat21 s) :=
    ⟨(canonical_flat_shape21 s).1,cap.2⟩
  have rep:=sample_forest_canonical_rep21 (canonicalFlat21 s) canonicalK
    (shadowGraph20 s) (macroPrimePositive21 s large) (cutoff18 (mu s.domains)) trees found
  change NativeCanonicalBranchesRep21
    ((trees.flatMap Controller18.PhaseTree18.exits).map (fun ds=>
      NativeBranch21.same ⟨n,decode19 (canonicalFlat21 s)⟩ (decode19 (phaseFlat21 s ds))))
    (macroTreeValues21 s trees) at rep
  rw [canonical_flat_source21] at rep
  exact rep

end SmallDiameterColoring.D3C65.Gain.Control21
