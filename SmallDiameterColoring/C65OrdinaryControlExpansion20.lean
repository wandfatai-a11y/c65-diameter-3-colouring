import SmallDiameterColoring.C65OrdinaryControlMacroCatalog20
import SmallDiameterColoring.C65OrdinaryControlPreliminary20
import SmallDiameterColoring.C65OrdinaryControlSource20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open Solver18 Parameters18 Preliminary18 Ordinary19 Ordinary20 SamplingRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def expansionAfterLargeBody20 : Expr := .letE (.call 9514 [.var 2,.var 3,.var 4])
  (.ite (.isnil (.var 0)) (.call 9880 [.var 3,.var 4,.var 5]) (.var 0))

def expansionBody20 : Expr := .letE (.call 15 [.var 1,.var 2])
  (.letE (.call 9341 [.var 0]) (.ite (.var 0) expansionAfterLargeBody20 .nil))

structure ExpansionCode20 (P : Program) : Prop where
  macroCode : MacroCode20 P
  preliminary : NativePreliminaryCode20 P
  h9341 : lookup P 9341=some largeExpr20
  h9514 : lookup P 9514=some nativePreliminaryBody20
  h9880 : lookup P 9880=some macroBody20

def largeNodeTime20 (P : Program) (p : Problem18) (large : largeCheck18 p.measure=true) : Nat :=
  nativePreliminaryTime20 P p.vertices p.graph.edges.length+
    (match select18 p.graph p.state with | none =>macroTime20 P p large | some _ =>0)+2*P.length+100

/-- No leaf tariff is inserted into a node which actually expands. -/
def nodeTariff20 (P : Program) (p : Problem18) : Nat :=
  muTime P p.vertices+largeTime20 P p.measure+
    (if h : largeCheck18 p.measure=true then largeNodeTime20 P p h else 0)+2*P.length+100

theorem expansion_after_large_execution20 (P : Program) (code : ExpansionCode20 P)
    (p : Problem18) (canonical : Canonical19 p) (large : largeCheck18 p.measure=true) :
    BoundedRun P [.nat 1,.nat p.measure,edgesVal p.graph,stateVal p.state,.nat p.vertices]
      expansionAfterLargeBody20 (nativeExpansionVal20 p) (largeNodeTime20 P p large) := by
  let env0:=[Value.nat 1,.nat p.measure,edgesVal p.graph,stateVal p.state,.nat p.vertices]
  let env1:=nativePreliminaryOptionVal20 p::env0
  obtain ⟨tp,ep,bp⟩:=native_preliminary_execution20 P code.preliminary p canonical
  have ap : Evals P env0 [.var 2,.var 3,.var 4] [edgesVal p.graph,stateVal p.state,.nat p.vertices] 16 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have called:=Eval.call ap code.h9514 ep
  cases selected : select18 p.graph p.state with
  | none =>
    obtain ⟨tm,em,bm⟩:=macro_execution20 P code.macroCode p canonical large
    have empty : nativePreliminaryOptionVal20 p=.nil := by simp only [nativePreliminaryOptionVal20,selected]
    have test : Eval P env1 (.isnil (.var 0)) (.nat 1) 2 := by
      exact Eval.isnil_nil (by simpa only [env1,empty] using Eval.var (p:=P) (env:=env1) (i:=0) rfl)
    have am : Evals P env1 [.var 3,.var 4,.var 5] [edgesVal p.graph,stateVal p.state,.nat p.vertices] 19 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
    have run:=Eval.letE called (Eval.ite_pos (no:=.var 0) (by decide : (1:Nat)≠0) test (Eval.call am code.h9880 em))
    have source : nativeExpansionVal20 p=macroBranchesVal20 p := by
      simp only [nativeExpansionVal20,nativeExpansion20,large,↓reduceIte,selected,macroBranchesVal20,macroBranches20,optionEnc20]
      cases forest : Controller18.ordinaryForest18 p.graph p.state <;> rfl
    refine ⟨16+tp+P.length+1+(2+(19+tm+P.length+1)+1+1)+1,?_,?_⟩
    · simpa only [expansionAfterLargeBody20,source,Nat.size_one] using run
    · simp only [largeNodeTime20,selected]
      omega
  | some r =>
    have value : nativePreliminaryOptionVal20 p=.pair (listVal ((nativePreliminary20 p r).map NativeBranch20.value)) .nil := by
      simp only [nativePreliminaryOptionVal20,selected]
    have test : Eval P env1 (.isnil (.var 0)) (.nat 0) 2 :=
      Eval.isnil_pair (by simpa only [env1,value] using Eval.var (p:=P) (env:=env1) (i:=0) rfl)
    have ret : Eval P env1 (.var 0) (nativePreliminaryOptionVal20 p) 1 := Eval.var rfl
    have run:=Eval.letE called (Eval.ite_zero (yes:=.call 9880 [.var 3,.var 4,.var 5]) test ret)
    have source : nativeExpansionVal20 p=nativePreliminaryOptionVal20 p := by
      simp only [nativeExpansionVal20,nativeExpansion20,large,↓reduceIte,selected,nativePreliminaryOptionVal20,optionEnc20]
    refine ⟨16+tp+P.length+1+(2+1+1)+1,?_,?_⟩
    · simpa only [expansionAfterLargeBody20,source] using run
    · simp only [largeNodeTime20,selected]
      omega

theorem expansion_execution20 (P : Program) (code : ExpansionCode20 P) (p : Problem18)
    (canonical : Canonical19 p) :
    BoundedRun P [edgesVal p.graph,stateVal p.state,.nat p.vertices] expansionBody20
      (nativeExpansionVal20 p) (nodeTariff20 P p) := by
  let env0:=[edgesVal p.graph,stateVal p.state,Value.nat p.vertices]
  let env1:=Value.nat p.measure::env0
  obtain ⟨tm,em,bm⟩:=mu_source_execution P code.macroCode.whole.grow.select.sampling.h0 code.macroCode.whole.grow.h14
    code.macroCode.whole.grow.select.sampling.h100 code.macroCode.whole.grow.select.sampling.h101 p.state canonical.1
  rw [(muC_spec p.state).1] at em
  obtain ⟨tl,el,bl⟩:=large_execution20 P code.macroCode.h104 code.macroCode.h9333 code.macroCode.h9334 p.measure
  have am : Evals P env0 [.var 1,.var 2] [stateVal p.state,.nat p.vertices] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have al : Evals P env1 [.var 0] [.nat p.measure] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  by_cases large : largeCheck18 p.measure=true
  · have cond : Eval P env1 (.call 9341 [.var 0]) (.nat 1) (3+tl+P.length+1) := by
      simpa only [large,boolVal,ite_true] using Eval.call al code.h9341 el
    obtain ⟨tn,en,bn⟩:=expansion_after_large_execution20 P code p canonical large
    have run:=Eval.letE (Eval.call am code.macroCode.whole.grow.h15 em)
      (Eval.letE cond (Eval.ite_pos (no:=.nil) (by decide : (1:Nat)≠0)
        (Eval.var (p:=P) (env:=Value.nat 1::env1) (i:=0) rfl) en))
    refine ⟨8+tm+P.length+1+((3+tl+P.length+1)+(1+tn+1+1)+1)+1,?_,?_⟩
    · simpa only [expansionBody20,env0,env1,Nat.size_one] using run
    · simp only [nodeTariff20,dif_pos large]
      omega
  · have small : largeCheck18 p.measure=false := Bool.eq_false_iff.mpr large
    have cond : Eval P env1 (.call 9341 [.var 0]) (.nat 0) (3+tl+P.length+1) := by
      simpa only [small,boolVal,ite_false,Bool.false_eq_true] using Eval.call al code.h9341 el
    have run:=Eval.letE (Eval.call am code.macroCode.whole.grow.h15 em)
      (Eval.letE cond (Eval.ite_zero (yes:=expansionAfterLargeBody20)
        (Eval.var (p:=P) (env:=Value.nat 0::env1) (i:=0) rfl) (Eval.nil _)))
    have source : nativeExpansionVal20 p=.nil := by
      simp only [nativeExpansionVal20,nativeExpansion20,small,Bool.false_eq_true,↓reduceIte,optionEnc20]
    refine ⟨8+tm+P.length+1+((3+tl+P.length+1)+(1+1+1)+1)+1,?_,?_⟩
    · simpa only [expansionBody20,env0,env1,source] using run
    · simp only [nodeTariff20,dif_neg large]
      omega

def controlExpansionEntries20 : Program := [(9505,expansionBody20)]

end SmallDiameterColoring.D3C65.OrdinaryControl20
