import SmallDiameterColoring.C65GainMacroPost21
import SmallDiameterColoring.C65GainSamplingShapes21
import SmallDiameterColoring.C65GainSamplingWholeSource21
import SmallDiameterColoring.C65GainCanonicalDomains21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation Physical19 Physical20 SamplingRAM21 SamplingRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

theorem decode_gain_tree_exits21 {n : Nat} (initial : Flat19 n) (tree : Controller18.PhaseTree18 n) :
    (decodeGainTree21 initial tree).exits=
      tree.exits.map (fun ds=>decode19 (phaseFlat21 initial ds)) := by
  induction tree with
  | rejected s => rfl
  | exit s => rfl
  | step s v c left right il ir =>
    simp only [decodeGainTree21,Phase18.PhaseTree18.exits,Controller18.PhaseTree18.exits,
      List.map_append,il,ir]

theorem decode_gain_forest_exits21 {n : Nat} (initial : Flat19 n) (trees : List (Controller18.PhaseTree18 n)) :
    (trees.map (decodeGainTree21 initial)).flatMap Phase18.PhaseTree18.exits=
      (trees.flatMap Controller18.PhaseTree18.exits).map (fun ds=>decode19 (phaseFlat21 initial ds)) := by
  induction trees with
  | nil => rfl
  | cons tree trees ih =>
    simp only [List.map_cons,List.flatMap_cons,List.map_append,decode_gain_tree_exits21,ih]

def macroNativeBranches21 {n : Nat} (initial : Flat19 n) (trees : List (Controller18.PhaseTree18 n)) :
    List (NativeBranch21 ⟨n,decode19 initial⟩) :=
  (trees.flatMap Controller18.PhaseTree18.exits).map
    (fun ds=>.same ⟨n,decode19 initial⟩ (decode19 (phaseFlat21 initial ds)))

theorem macro_tree_values_canonical_rep21 {n : Nat} (initial : Flat19 n)
    (canonical : CanonicalFlat21 initial) (trees : List (Controller18.PhaseTree18 n))
    (sub : ∀ds∈trees.flatMap Controller18.PhaseTree18.exits,ds.Sublist initial.domains) :
    NativeCanonicalBranchesRep21 (macroNativeBranches21 initial trees) (macroTreeValues21 initial trees) := by
  have all : ∀xs : List (State n), (∀ds∈xs,ds.Sublist initial.domains) →
      List.Forall₂ NativeCanonicalBranchRep21
        (xs.map (fun ds=>NativeBranch21.same ⟨n,decode19 initial⟩ (decode19 (phaseFlat21 initial ds))))
        (xs.map (domainBranchValue21 initial)) := by
    intro xs hs
    induction xs with
    | nil => exact .nil
    | cons ds xs ih =>
      refine .cons ⟨phaseFlat21 initial ds,rfl,?_,rfl⟩ (ih (fun d hd=>hs d (by simp [hd])))
      exact ⟨(hs ds (by simp)).length_le.trans canonical.1,canonical.2⟩
  exact all _ sub

theorem macro_forest_canonical_rep21 {n : Nat} (initial : Flat19 n)
    (canonical : CanonicalFlat21 initial) (rows : List (SmallDiameterColoring.C65.Geometry17.Route n×Nat))
    (seeds : List (Fin n)) (fuel : Nat) :
    NativeCanonicalBranchesRep21 (macroNativeBranches21 initial (forestGain21 initial rows seeds fuel))
      (macroTreeValues21 initial (forestGain21 initial rows seeds fuel)) :=
  macro_tree_values_canonical_rep21 initial canonical _
    (forest_gain_exits_sublist21 initial rows seeds fuel)

theorem sample_forest_canonical_rep21 {n p : Nat} (initial : Flat19 n)
    (canonical : CanonicalFlat21 initial) (G : EGraph n) (hp : 0<p) (j : Nat)
    (trees : List (Controller18.PhaseTree18 n))
    (found : sampleForestGain21 G initial hp j=some trees) :
    NativeCanonicalBranchesRep21 (macroNativeBranches21 initial trees) (macroTreeValues21 initial trees) := by
  unfold sampleForestGain21 at found
  cases seed : (chooseSeedC20 G initial.domains hp j).1 with
  | none => simp only [seed] at found;contradiction
  | some seed =>
    simp only [seed] at found
    cases Option.some.inj found
    exact macro_forest_canonical_rep21 initial canonical _ _ _

theorem native_macro_source21 {n : Nat} (initial : Flat19 n)
    (canonical : initial.domains=encodedState (decode19 initial))
    (large : Parameters18.largeCheck18 (mu (encodedState (decode19 initial)))=true) :
    let m:=mu (encodedState (decode19 initial))
    let hp : 0<Parameters18.primeValue18 m :=
      lt_trans (Parameters18.quantitative18 m large).positive (Parameters18.quantitative18 m large).primeLower
    (sampleForestGain21 (shadowGraph (decode19 initial)) initial hp (Parameters18.cutoff18 m)).map
      (macroNativeBranches21 initial)=
      (Phase18.gainForest18 (decode19 initial)).map
        (fun trees=>(trees.flatMap Phase18.PhaseTree18.exits).map (NativeBranch21.same ⟨n,decode19 initial⟩)) := by
  dsimp only
  have eq:=gain_sample_article_source21 initial canonical large
  have mapped:=congrArg (Option.map (fun trees : List (Phase18.PhaseTree18 n)=>
    (trees.flatMap Phase18.PhaseTree18.exits).map (NativeBranch21.same ⟨n,decode19 initial⟩))) eq
  simpa only [Option.map_map,Function.comp_def,decode_gain_forest_exits21,List.map_map,macroNativeBranches21] using mapped

end SmallDiameterColoring.D3C65.Gain.Control21
