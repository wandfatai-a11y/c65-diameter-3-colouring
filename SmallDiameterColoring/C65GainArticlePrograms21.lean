import SmallDiameterColoring.C65GainControllerSolve21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Catalog20
open Physical19 Physical20 SamplingRAM20 SamplingRAM21 Solver18
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- The measure is computed from the actual output of initial propagation.
Rejected initial states reach the paid rejection routine before any expansion. -/
def gainArticleBody21 : Expr := .letE (.call 9008 [.var 0,.var 2,.var 1])
  (.letE (.call 15 [.var 0,.var 1])
    (.letE (.bin .add (.var 0) (.lit 1)) (.call 13106 [.var 3,.var 2,.var 5,.var 0])))

def gainArticleEntries21 : Program := [(13109,gainArticleBody21)]

def gainInitialProblem21 {n : Nat} (s : Flat19 n) : Problem18 := ⟨n,decode19 (closeC19 s).1⟩

theorem gain_initial_canonical21 {n : Nat} (s : Flat19 n) (cap : CanonicalFlat21 s) :
    CanonicalFlat21 (closeC19 s).1 := by
  refine ⟨(close_domains_sublist20 s).length_le.trans cap.1,?_,?_⟩
  · simpa only [close_tables19] using cap.2.1
  · simpa only [close_tables19] using cap.2.2

theorem gain_initial_measure21 {n : Nat} (s : Flat19 n) :
    (gainInitialProblem21 s).measure=articleMeasure18 (decode19 s) := by
  simp only [gainInitialProblem21,Problem18.measure,close_result19,articleMeasure18]

def gainArticlePrice21 (P : Program) (nodeTariff : Problem18→Nat) {n : Nat} (s : Flat19 n) : Nat :=
  let p:=gainInitialProblem21 s
  (P.length+1)*(1000000000000*(n+3)^8)+muTime P n+
    scalarCost .add p.measure 1+gainSolvePrice21 P nodeTariff (p.measure+1) p+3*P.length+200

theorem gain_article_execution21 (P : Program) (nodeBody : Expr)
    (code : GainRecursionCode21 P nodeBody)
    (closure : PreservesLookup20 completeClosureProgram19 P)
    (h9008 : lookup P 9008=some completeCloseBody19)
    (h14 : lookup P 14=some muScanBody)
    (h15 : lookup P 15=some muBody) (nodeTariff : Problem18→Nat)
    (nodeRun : ∀p,∀s : Flat19 p.vertices,decode19 s=p.data → CanonicalFlat21 s →
      ∃out,BoundedRun P [.nat p.vertices,stateVal s.domains,pairsVal s.tables]
        nodeBody (optionEnc20 listVal out) (nodeTariff p) ∧ GainExpansionRep21 p out)
    {n : Nat} (s : Flat19 n) (cap : CanonicalFlat21 s) :
    BoundedRun P [.nat n,stateVal s.domains,pairsVal s.tables] gainArticleBody21
      (answerVal21 (articleSolve18 (decode19 s))) (gainArticlePrice21 P nodeTariff s) := by
  let child:=(closeC19 s).1
  let p:=gainInitialProblem21 s
  have childCap:=gain_initial_canonical21 s cap
  obtain ⟨tc,ec,bc⟩:=complete_closure_RAM19 s cap.2.2 cap.1 cap.2.1
  obtain ⟨uc,ec',bc'⟩:=eval_transport20 closure ec
  have paidC:=bc'.trans (Nat.mul_le_mul_left (P.length+1) bc)
  obtain ⟨tm,em,bm⟩:=mu_source_execution P (code.leaf _ _ rfl) h14
    (code.leaf _ _ rfl) (code.leaf _ _ rfl) child.domains childCap.1
  have measure:mu child.domains=p.measure := by rw [gain_domain_measure21];rfl
  rw [(muC_spec child.domains).1,measure] at em
  obtain ⟨ts,es,bs⟩:=gain_solve_native_execution21 P nodeBody code nodeTariff nodeRun
    (p.measure+1) p child rfl childCap
  have tables:child.tables=s.tables:=close_tables19 s
  rw [tables] at es
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables]
  let env1:=stateVal child.domains::env0
  let env2:=Value.nat p.measure::env1
  let env3:=Value.nat (p.measure+1)::env2
  have ac:Evals P env0 [.var 0,.var 2,.var 1] [.nat n,pairsVal s.tables,stateVal s.domains] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have am:Evals P env1 [.var 0,.var 1] [stateVal child.domains,.nat n] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have add:Eval P env2 (.bin .add (.var 0) (.lit 1)) (.nat (p.measure+1))
      (3+scalarCost .add p.measure 1) := by
    simpa only [evalOp,Nat.size_one,Nat.reduceAdd] using
      Eval.bin .add (Eval.var (p:=P) (env:=env2) (i:=0) rfl) (Eval.lit env2 1)
  have args:Evals P env3 [.var 3,.var 2,.var 5,.var 0]
      [.nat n,stateVal child.domains,pairsVal s.tables,.nat (p.measure+1)] 19 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil _))))
  have run:=Eval.letE (Eval.call ac h9008 ec')
    (Eval.letE (Eval.call am h15 em) (Eval.letE add (Eval.call args code.h13106 es)))
  have source:solveNative21 (p.measure+1) p=articleSolve18 (decode19 s) := by
    rw [solve_native_source21]
    simp only [articleSolve18,p,gainInitialProblem21,Problem18.measure,close_result19]
    congr 1
    exact congrArg (fun I : Instance n => (⟨n,I⟩ : Problem18)) (close_result19 s)
  rw [source] at run
  refine ⟨_,run,?_⟩
  · have c:uc≤(P.length+1)*(1000000000000*(n+3)^8):=paidC
    change _≤(P.length+1)*(1000000000000*(n+3)^8)+muTime P n+
      scalarCost .add p.measure 1+gainSolvePrice21 P nodeTariff (p.measure+1) p+3*P.length+200
    change tm≤muTime P n at bm
    omega

end SmallDiameterColoring.D3C65.Gain.Control21
