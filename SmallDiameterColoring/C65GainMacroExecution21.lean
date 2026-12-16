import SmallDiameterColoring.C65GainMacroCatalog21
import SmallDiameterColoring.C65GainShadowRAM20

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Parameters SIM14.Catalog20
open Physical19 Physical20 SamplingRAM21 SamplingRAM20 SamplingCost19 Ordinary20 Parameters18
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def macroPrimePositive21 {n : Nat} (s : Flat19 n) (large : largeCheck18 (mu s.domains)=true) :
    0<primeValue18 (mu s.domains) :=
  lt_trans (quantitative18 _ large).positive (quantitative18 _ large).primeLower

def macroForest21 {n : Nat} (s : Flat19 n) (large : largeCheck18 (mu s.domains)=true) :=
  sampleForestGain21 (shadowGraph20 s) (canonicalFlat21 s) (macroPrimePositive21 s large) (cutoff18 (mu s.domains))

def macroEntryFee21 (P : Program) {n : Nat} (s : Flat19 n) (large : largeCheck18 (mu s.domains)=true) : Nat :=
  (P.length+1)*canonicalDomainsFee21 n s.domains.length+
    (P.length+1)*(1000000000000000*(n+3)^8)+muTime P n+
    (strictPrimeBudget19 P (mu s.domains)+6)+cutoffTime20 P (mu s.domains)+
    (P.length+1)*sampleForestGainPrice21 sampleForestGainProgram21 (shadowGraph20 s) (canonicalFlat21 s)
      (macroPrimePositive21 s large) (cutoff18 (mu s.domains))+
    (P.length+1)*macroPostFee21 macroPostProgram21 (macroForest21 s large)+7*P.length+200

/-- The macro computes its own canonical lists, strong-support graph, measure,
prime, cutoff, complete sampler forest and physically packed children. -/
theorem macro_entry_execution21 {n : Nat} (P : Program) (code : MacroEntryCode21 P)
    (s : Flat19 n) (cap : CanonicalFlat21 s) (large : largeCheck18 (mu s.domains)=true) :
    BoundedRun P [.nat n,stateVal s.domains,pairsVal s.tables] macroEntryBody21
      (optionEnc20 (fun trees=>listVal (macroTreeValues21 s trees)) (macroForest21 s large))
      (macroEntryFee21 P s large) := by
  let m:=mu s.domains
  let p:=primeValue18 m
  let j:=cutoff18 m
  let K:=canonicalFlat21 s
  let G:=shadowGraph20 s
  let forest:=macroForest21 s large
  have measureK:mu K.domains=m := by
    rw [gain_domain_measure21 K,canonical_flat_source21,←gain_domain_measure21 s]
  obtain ⟨tc,ec,bc⟩:=canonical_domains_execution21 s
  obtain ⟨uc,ec',bc'⟩:=eval_transport20 code.canonical ec
  have paidC:=bc'.trans (Nat.mul_le_mul_left (P.length+1) bc)
  obtain ⟨ts,es,bs⟩:=shadow_construction_execution20 s cap.2.2 cap.2.1
  obtain ⟨us,es',bs'⟩:=eval_transport20 code.shadow es
  have paidS:=bs'.trans (Nat.mul_le_mul_left (P.length+1) bs)
  obtain ⟨tm,em,bm⟩:=mu_source_execution P code.h0 code.h14 code.h100 code.h101 K.domains
    (canonical_flat_shape21 s).1
  rw [(muC_spec K.domains).1,measureK] at em
  obtain ⟨tp,ep,bp⟩:=prime_value_generic_execution20 P code.h100 code.h101 code.h110 code.h111 code.h112 m
  obtain ⟨tj,ej,bj⟩:=cutoff_execution20 P code.h104 code.h9333 code.h9334 code.h100 code.h101
    code.h110 code.h111 code.h112 code.h9335 m
  obtain ⟨tw,ew,bw⟩:=whole_gain_closed_execution21 G K (canonical_flat_shape21 s).1
    (shadow_edges_length20 s) cap.2.1 cap.2.2 (macroPrimePositive21 s large) j
  obtain ⟨uw,ew',bw'⟩:=eval_transport20 code.whole ew
  have paidW:=bw'.trans (Nat.mul_le_mul_left (P.length+1) bw)
  obtain ⟨tx,ex,bx⟩:=macro_post_closed_execution21 s forest
  obtain ⟨ux,ex',bx'⟩:=eval_transport20 code.post ex
  have paidX:=bx'.trans (Nat.mul_le_mul_left (P.length+1) bx)
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables]
  let env1:=stateVal K.domains::env0
  let env2:=edgesVal G::env1
  let env3:=Value.nat m::env2
  let env4:=Value.nat p::env3
  let env5:=Value.nat j::env4
  let env6:=optionEnc20 (fun trees=>listVal (trees.map treeVal20)) forest::env5
  have ac:Evals P env0 [.var 0,.var 1] [.nat n,stateVal s.domains] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have aS:Evals P env1 [.var 1,.var 3] [.nat n,pairsVal s.tables] 9 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have am:Evals P env2 [.var 1,.var 2] [stateVal K.domains,.nat n] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have ap:Evals P env3 [.var 0] [.nat m] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have aj:Evals P env4 [.var 1] [.nat m] 4 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have aw:Evals P env5 [.var 3,.var 4,.var 5,.var 1,.var 0,.var 7]
      [edgesVal G,stateVal K.domains,.nat n,.nat p,.nat j,pairsVal s.tables] 33 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))))
  have ax:Evals P env6 [.var 0,.var 6,.var 8]
      [optionEnc20 (fun trees=>listVal (trees.map treeVal20)) forest,.nat n,pairsVal s.tables] 21 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have run:=Eval.letE (Eval.call ac code.h13012 ec')
    (Eval.letE (Eval.call aS code.h9606 es')
      (Eval.letE (Eval.call am code.h15 em)
        (Eval.letE (Eval.call ap code.h9335 ep)
          (Eval.letE (Eval.call aj code.h9340 ej)
            (Eval.letE (Eval.call aw code.h12005 ew') (Eval.call ax code.h13112 ex'))))))
  refine ⟨(6+uc+P.length+1)+((9+us+P.length+1)+((8+tm+P.length+1)+((3+tp+P.length+1)+((4+tj+P.length+1)+((33+uw+P.length+1)+(21+ux+P.length+1)+1)+1)+1)+1)+1)+1,?_,?_⟩
  · exact run
  · change uc≤(P.length+1)*canonicalDomainsFee21 n s.domains.length at paidC
    change us≤(P.length+1)*(1000000000000000*(n+3)^8) at paidS
    change tm≤muTime P n at bm
    change tp≤strictPrimeBudget19 P (mu s.domains)+6 at bp
    change tj≤cutoffTime20 P (mu s.domains) at bj
    change uw≤(P.length+1)*sampleForestGainPrice21 sampleForestGainProgram21 G K
      (macroPrimePositive21 s large) j at paidW
    change ux≤(P.length+1)*macroPostFee21 macroPostProgram21 forest at paidX
    simp only [macroEntryFee21]
    dsimp only [G,K,m,p,j,forest] at *
    omega

theorem macro_entry_closed_execution21 {n : Nat} (s : Flat19 n) (cap : CanonicalFlat21 s)
    (large : largeCheck18 (mu s.domains)=true) :
    BoundedRun macroEntryProgram21 [.nat n,stateVal s.domains,pairsVal s.tables] macroEntryBody21
      (optionEnc20 (fun trees=>listVal (macroTreeValues21 s trees)) (macroForest21 s large))
      (macroEntryFee21 macroEntryProgram21 s large) :=
  macro_entry_execution21 macroEntryProgram21 macro_entry_code21 s cap large

end SmallDiameterColoring.D3C65.Gain.Control21
