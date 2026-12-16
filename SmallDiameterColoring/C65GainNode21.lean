import SmallDiameterColoring.C65GainNodeCatalog21
import SmallDiameterColoring.C65GainNodeRepresentation21
import SmallDiameterColoring.C65GainMacroClosedSource21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 Physical19 Physical20 Physical21 Phase18 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open Ordinary20 Parameters18
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def gainNodeFee21 {n : Nat} (s : Flat19 n) : Nat :=
  muTime gainNodeProgram21 n+largeTime20 gainNodeProgram21 (mu s.domains)+
    (gainNodeProgram21.length+1)*preliminaryDispatcherFee21 s+
    (if h:largeCheck18 (mu s.domains)=true then
      match selectRule18 (decode19 s) with
      | none => (gainNodeProgram21.length+1)*macroEntryFee21 macroEntryProgram21 s h
      | some _ => 0
     else 0)+
    5*gainNodeProgram21.length+400

theorem gain_node_execution21 {n : Nat} (s : Flat19 n) (cap:CanonicalFlat21 s) :
    ∃out,BoundedRun gainNodeProgram21 [.nat n,stateVal s.domains,pairsVal s.tables]
      gainNodeBody21 (preliminaryOptionVal21 out) (gainNodeFee21 s) ∧ ExpansionRep21 s out :=by
  let P:=gainNodeProgram21
  let m:=mu s.domains
  let env:=[Value.nat n,stateVal s.domains,pairsVal s.tables]
  let env1:=Value.nat m::env
  have measure:(⟨n,decode19 s⟩:Solver18.Problem18).measure=m:=by exact (SamplingRAM21.gain_domain_measure21 s).symm
  obtain ⟨tm,em,bm⟩:=mu_source_execution P rfl rfl rfl rfl s.domains cap.1
  rw [(muC_spec s.domains).1] at em
  have ma:Evals P env [.var 1,.var 0] [stateVal s.domains,.nat n] 6:=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have mc:=Eval.call ma (show lookup P 15=some muBody from rfl) em
  obtain ⟨tl,el,bl⟩:=large_execution20 P rfl rfl rfl m
  have la:Evals P env1 [.var 0] [.nat m] 3:=Evals.cons (Eval.var rfl) (Evals.nil _)
  have lc:=Eval.call la (show lookup P 9341=some largeExpr20 from rfl) el
  cases large:largeCheck18 m with
  | false =>
      rw [large] at lc
      have continuation:=Eval.ite_zero (yes:=.letE (.call 14004 [.var 2,.var 3,.var 4])
        (.ite (.isnil (.var 0)) (.call 13113 [.var 3,.var 4,.var 5]) (.var 0)))
        (show Eval P (Value.nat 0::env1) (.var 0) (.nat 0) 1 from Eval.var rfl)
        (Eval.nil (Value.nat 0::env1))
      have run:=Eval.letE mc (Eval.letE lc continuation)
      refine ⟨none,⟨_,run,?_⟩,?_⟩
      · unfold gainNodeFee21
        dsimp only [P,m,env,env1] at *
        simp only [large,Bool.false_eq_true,↓reduceDIte]
        omega
      · simp only [ExpansionRep21,nativeExpansion21,measure,large,Bool.false_eq_true,↓reduceIte]
  | true =>
      rw [large] at lc
      let env2:=Value.nat 1::env1
      obtain ⟨pre,⟨tp,ep,bp⟩,prep⟩:=preliminary_dispatcher_execution21 s cap
      obtain ⟨up,ep',bp'⟩:=eval_transport20 node_preserves_preliminary21 ep
      have paidP:=bp'.trans (Nat.mul_le_mul_left (P.length+1) bp)
      have pa:Evals P env2 [.var 2,.var 3,.var 4] [.nat n,stateVal s.domains,pairsVal s.tables] 16:=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
      have pc:=Eval.call pa (show lookup P 14004=some preliminaryDispatcherBody21 from rfl) ep'
      cases pre with
      | some vs =>
          obtain ⟨r,selected⟩:∃r,selectRule18 (decode19 s)=some r:=by
            cases found:selectRule18 (decode19 s) with
            | none => simp only [PreliminaryDispatchRep21,found] at prep
            | some r => exact ⟨r,rfl⟩
          have rep:NativeCanonicalBranchesRep21 (nativePreliminary21 ⟨n,decode19 s⟩ r) vs:=by
            simpa only [PreliminaryDispatchRep21,selected] using prep
          have condition:=Eval.isnil_pair (show Eval P (preliminaryOptionVal21 (some vs)::env2) (.var 0)
            (preliminaryOptionVal21 (some vs)) 1 from Eval.var rfl)
          have keep:=Eval.ite_zero (yes:=.call 13113 [.var 3,.var 4,.var 5]) condition
            (show Eval P (preliminaryOptionVal21 (some vs)::env2) (.var 0) (preliminaryOptionVal21 (some vs)) 1 from Eval.var rfl)
          have continuation:=Eval.ite_pos (no:=.nil) (by decide : (1:Nat)≠0)
            (show Eval P env2 (.var 0) (.nat 1) 1 from Eval.var rfl) (Eval.letE pc keep)
          have run:=Eval.letE mc (Eval.letE lc continuation)
          refine ⟨some vs,⟨_,run,?_⟩,?_⟩
          · unfold gainNodeFee21
            dsimp only [P,m,env,env1,env2] at *
            rw [dif_pos large]
            simp only [selected,Nat.size_one]
            omega
          · simpa only [ExpansionRep21,nativeExpansion21,measure,large,↓reduceIte,selected] using rep
      | none =>
          have selected:selectRule18 (decode19 s)=none:=(preliminary_dispatch_none21 s none prep).mp rfl
          obtain ⟨tg,eg,bg⟩:=macro_entry_closed_execution21 s cap large
          obtain ⟨ug,eg',bg'⟩:=eval_transport20 node_preserves_macro21 eg
          have paidG:=bg'.trans (Nat.mul_le_mul_left (P.length+1) bg)
          let forest:=macroForest21 s large
          have ga:Evals P (.nil::env2) [.var 3,.var 4,.var 5] [.nat n,stateVal s.domains,pairsVal s.tables] 19:=
            Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
          have gc:=Eval.call ga (show lookup P 13113=some macroEntryBody21 from rfl) eg'
          cases found:forest with
          | none =>
              have concrete:macroForest21 s large=none:=found
              rw [concrete] at gc
              have condition:=Eval.isnil_nil (show Eval P (.nil::env2) (.var 0) .nil 1 from Eval.var rfl)
              have choose:=Eval.ite_pos (no:=.var 0) (by decide : (1:Nat)≠0) condition gc
              have continuation:=Eval.ite_pos (no:=.nil) (by decide : (1:Nat)≠0)
                (show Eval P env2 (.var 0) (.nat 1) 1 from Eval.var rfl) (Eval.letE pc choose)
              have run:=Eval.letE mc (Eval.letE lc continuation)
              refine ⟨none,⟨_,run,?_⟩,?_⟩
              · unfold gainNodeFee21
                dsimp only [P,m,env,env1,env2] at *
                rw [dif_pos large]
                simp only [selected,Nat.size_one]
                nlinarith only [bm,bl,paidP,paidG]
              · have source:=macro_forest_source21 s large
                rw [concrete] at source
                simp only [Option.map_none] at source
                simp only [ExpansionRep21,nativeExpansion21,measure,large,↓reduceIte,selected,←source]
                trivial
          | some trees =>
              have concrete:macroForest21 s large=some trees:=found
              rw [concrete] at gc
              let vs:=macroTreeValues21 s trees
              have condition:=Eval.isnil_nil (show Eval P (.nil::env2) (.var 0) .nil 1 from Eval.var rfl)
              have choose:=Eval.ite_pos (no:=.var 0) (by decide : (1:Nat)≠0) condition gc
              have continuation:=Eval.ite_pos (no:=.nil) (by decide : (1:Nat)≠0)
                (show Eval P env2 (.var 0) (.nat 1) 1 from Eval.var rfl) (Eval.letE pc choose)
              have run:=Eval.letE mc (Eval.letE lc continuation)
              refine ⟨some vs,⟨_,run,?_⟩,?_⟩
              · unfold gainNodeFee21
                dsimp only [P,m,env,env1,env2] at *
                rw [dif_pos large]
                simp only [selected,Nat.size_one]
                nlinarith only [bm,bl,paidP,paidG]
              · have source:=macro_forest_source21 s large
                rw [concrete] at source
                simp only [Option.map_some] at source
                have rep:=macro_forest_values_canonical_rep21 s cap large trees concrete
                simpa only [ExpansionRep21,nativeExpansion21,measure,large,↓reduceIte,selected,←source] using rep

end SmallDiameterColoring.D3C65.Gain.Control21
