import SmallDiameterColoring.C65GeometryExact20

namespace SmallDiameterColoring.D3C65.GeometryRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19 SamplingRAM20
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def graphContext20 {n : Nat} (G : EGraph n) (s : State n) : Value :=
  .pair (edgesVal G) (.pair (stateVal s) (.nat n))

def canonicalTestBody20 : Expr :=
  .letE (.call 9400 [.fst (.snd (.var 1)),.fst (.var 0)])
    (.letE (.call 9400 [.fst (.snd (.var 2)),.snd (.var 1)])
      (.letE (.bin .lt (.fst (.var 2)) (.snd (.var 2)))
        (.letE (.call 9815 [.fst (.var 4),.fst (.snd (.var 4)),.fst (.var 3),.snd (.var 3),.snd (.snd (.var 4))])
          (andExpr (.var 3) (andExpr (.var 2) (andExpr (.var 1) (.var 0)))))))

def canonicalFilterBody20 : Expr := filterLoopBody 9817 9816

def canonicalBody20 : Expr := .letE (.call 9806 [.var 2])
  (.call 9817 [.var 0,.pair (.var 1) (.pair (.var 2) (.var 3))])

def canonicalTestRAMBudget20 (P : Program) (n L e : Nat) : Nat :=
  2*ternaryFactor20 P n*ternaryBudget19 n L+exactRAMBudget20 P n L e+
    scalarCeiling (n+3)+4*P.length+200

def canonicalRAMBudget20 (P : Program) (n L e : Nat) : Nat :=
  pairsRAMBudget20 P n+loopFactor P (canonicalTestRAMBudget20 P n L e)*
    (n*n*(testBudget19 n L e+4)+1)+2*P.length+50

theorem canonical_test_eval20 {n : Nat} (P : Program) (code : GeometryCode20 P)
    (h9815 : lookup P 9815=some exactThreeBody20) (G : EGraph n) (s : State n) (v w : Fin n) :
    BoundedRun P [pairVal (indexPair (v,w)),graphContext20 G s] canonicalTestBody20
      (boolVal (canonicalTest19 G s (v,w)).1) (canonicalTestRAMBudget20 P n s.length G.edges.length) := by
  let A:=(ternary19 s v).1
  let B:=(ternary19 s w).1
  let O:=(lt19 v.val w.val).1
  let R:=(exactThree19 G s v w).1
  let env0:=[pairVal (indexPair (v,w)),graphContext20 G s]
  let envA:=boolVal A::env0
  let envB:=boolVal B::envA
  let envO:=boolVal O::envB
  let envR:=boolVal R::envO
  obtain ⟨ta,ea,ba⟩:=ternary_eval20 P code.h0 s v
  obtain ⟨tb,eb,bb⟩:=ternary_eval20 P code.h0 s w
  obtain ⟨tr,er,br⟩:=exact_three_eval20 P code G s v w
  have aa:Evals P env0 [.fst (.snd (.var 1)),.fst (.var 0)] [stateVal s,.nat v.val] 9 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
  have ab:Evals P envA [.fst (.snd (.var 2)),.snd (.var 1)] [stateVal s,.nat w.val] 11 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
  have order : Eval P envB (.bin .lt (.fst (.var 2)) (.snd (.var 2)))
      (boolVal O) (8+scalarCost .lt v.val w.val) := by
    by_cases h : v.val<w.val <;> simpa [O,lt19,natOp19,boolVal,evalOp,indexPair,h] using Eval.bin .lt
      (Eval.fst (Eval.var (p:=P) (env:=envB) (i:=2) rfl))
      (Eval.snd (Eval.var (p:=P) (env:=envB) (i:=2) rfl))
  have ar:Evals P envO [.fst (.var 4),.fst (.snd (.var 4)),.fst (.var 3),.snd (.var 3),.snd (.snd (.var 4))]
      [edgesVal G,stateVal s,.nat v.val,.nat w.val,.nat n] 36 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.snd (Eval.var rfl))
        (Evals.cons (Eval.snd (Eval.snd (Eval.var rfl))) (Evals.nil _)))))
  have va:BoundedRun P envR (.var 3) (boolVal A) 4 := ⟨_,Eval.var rfl,le_rfl⟩
  have vb:BoundedRun P envR (.var 2) (boolVal B) 3 := ⟨_,Eval.var rfl,le_rfl⟩
  have vo:BoundedRun P envR (.var 1) (boolVal O) 2 := ⟨_,Eval.var rfl,le_rfl⟩
  have vr:BoundedRun P envR (.var 0) (boolVal R) 1 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨t,ev,bt⟩:=and_eval20 va (and_eval20 vb (and_eval20 vo vr))
  have all:=Eval.letE (Eval.call aa code.h9400 ea) (Eval.letE (Eval.call ab code.h9400 eb)
    (Eval.letE order (Eval.letE (Eval.call ar h9815 er) ev)))
  refine ⟨9+ta+P.length+1+(11+tb+P.length+1+(8+scalarCost .lt v.val w.val+(36+tr+P.length+1+t+1)+1)+1)+1,?_,?_⟩
  · simpa only [canonicalTestBody20,canonicalTest19,A,B,O,R,Bool.and_assoc] using all
  · have a:=ternary_bound19 s v
    have b:=ternary_bound19 s w
    have fee : scalarCost .lt v.val w.val≤scalarCeiling (n+3) := by
      apply scalarCost_bound <;> (try simp only [evalOp])
      · have:=v.isLt;omega
      · have:=w.isLt;omega
      · split <;> omega
    unfold canonicalTestRAMBudget20
    nlinarith

theorem canonical_eval20 {n : Nat} (P : Program) (code : GeometryCode20 P)
    (h9815 : lookup P 9815=some exactThreeBody20) (h9816 : lookup P 9816=some canonicalTestBody20)
    (h9817 : lookup P 9817=some canonicalFilterBody20) (G : EGraph n) (s : State n) :
    BoundedRun P [edgesVal G,stateVal s,.nat n] canonicalBody20
      (pairsVal ((canonical19 G s).1.map indexPair)) (canonicalRAMBudget20 P n s.length G.edges.length) := by
  let xs:=(allPairs19 n).1
  have each : ∀e∈xs, BoundedRun P [pairVal (indexPair e),graphContext20 G s] canonicalTestBody20
      (boolVal (canonicalTest19 G s e).1)
      (canonicalTestRAMBudget20 P n s.length G.edges.length*(canonicalTest19 G s e).2) := by
    intro e he
    obtain ⟨t,ev,bt⟩:=canonical_test_eval20 P code h9815 G s e.1 e.2
    have positive : 1≤(canonicalTest19 G s e).2 := by dsimp only [canonicalTest19];omega
    exact ⟨t,ev,bt.trans (by nlinarith)⟩
  obtain ⟨tf,ef,bf⟩:=filter_loop_execution P 9817 9816 canonicalTestBody20 h9817 h9816
    (fun e : Fin n×Fin n => pairVal (indexPair e)) (canonicalTest19 G s) xs (graphContext20 G s)
    (canonicalTestRAMBudget20 P n s.length G.edges.length) each
  have count : xs.length=n*n := by dsimp only [xs];rw [all_pairs_value19,SmallDiameterColoring.C65.Geometry17.allPairs_length]
  have bound:=Costed.filterM_bound (canonicalTest19 G s) xs (testBudget19 n s.length G.edges.length)
    (by intro e he;exact canonical_test_bound19 G s e)
  rw [count] at bound
  have fbound:=bf.trans (Nat.mul_le_mul_left _ bound)
  obtain ⟨tp,ep,bp⟩:=all_pairs_eval20 (n:=n) P code.h100 code.h101 code.h9802 code.h9803 code.h9804 code.h9805
  let env0:=[edgesVal G,stateVal s,.nat n]
  let env1:=pairsVal (xs.map indexPair)::env0
  have ap:Evals P env0 [.var 2] [.nat n] 5 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have af:Evals P env1 [.var 0,.pair (.var 1) (.pair (.var 2) (.var 3))]
      [pairsVal (xs.map indexPair),graphContext20 G s] 15 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.var rfl))) (Evals.nil _))
  have filter : Eval P [pairsVal (xs.map indexPair),graphContext20 G s] canonicalFilterBody20
      (pairsVal ((canonical19 G s).1.map indexPair)) tf := by
    simpa only [canonical19,xs,pairsVal,List.map_map,Function.comp_def,canonicalFilterBody20] using ef
  refine ⟨5+tp+P.length+1+(15+tf+P.length+1)+1,?_,?_⟩
  · exact Eval.letE (Eval.call ap code.h9806 ep) (Eval.call af h9817 filter)
  · have pbound:=all_pairs_bound19 n
    have pp:=bp.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left (pairFactor20 P) pbound) (rangeTime P n)) (2*P.length)) 20)
    unfold canonicalRAMBudget20 pairsRAMBudget20
    nlinarith

end SmallDiameterColoring.D3C65.GeometryRAM20
