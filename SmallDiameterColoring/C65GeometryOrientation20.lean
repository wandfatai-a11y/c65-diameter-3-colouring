import SmallDiameterColoring.C65GeometryChoice20
import SmallDiameterColoring.C65DegreeReuse20

namespace SmallDiameterColoring.D3C65.GeometryRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19 SamplingRAM20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def reverseRouteBody20 : Expr :=
  .pair (.fst (.snd (.snd (.snd (.var 2)))))
    (.pair (.fst (.snd (.snd (.var 2)))) (.pair (.fst (.snd (.var 2))) (.pair (.fst (.var 2)) .nil)))

def orientedBody20 : Expr :=
  .letE (.call 9819 [.var 0,.var 1])
    (.letE (.call 22 [.fst (.var 2),.fst (.snd (.var 2)),.fst (.snd (.snd (.var 0))),.snd (.snd (.var 2))])
      (.letE (.call 22 [.fst (.var 3),.fst (.snd (.var 3)),.fst (.snd (.var 1)),.snd (.snd (.var 3))])
        (.ite (.bin .le (.var 1) (.var 0)) (.var 2) reverseRouteBody20)))

def orientedRAMBudget20 (P : Program) (n L e : Nat) : Nat :=
  rawRAMBudget20 P n L e+2*degreeFactor20 P n+scalarCeiling (n+3)+3*P.length+200

structure OrientationCode20 (P : Program) extends GeometryCode20 P : Prop where
  h14 : lookup P 14=some muScanBody
  h20 : lookup P 20=some ternaryBody15
  h21 : lookup P 21=some degreeScanBody15
  h22 : lookup P 22=some degreeBody15
  h9819 : lookup P 9819=some rawChoiceBody20

theorem oriented_eval20 {n : Nat} (P : Program) (code : OrientationCode20 P)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v w : Fin n) :
    BoundedRun P [pairVal (indexPair (v,w)),graphContext20 G s] orientedBody20
      (routeVal20 (oriented19 G s (v,w)).1) (orientedRAMBudget20 P n s.length G.edges.length) := by
  let r:=(rawChoice19 G s (v,w)).1
  let db:=(degree19 G s r.b).1
  let da:=(degree19 G s r.a).1
  let env0:=[pairVal (indexPair (v,w)),graphContext20 G s]
  let envR:=routeVal20 r::env0
  let envB:=Value.nat db::envR
  let envA:=Value.nat da::envB
  obtain ⟨tr,er,br⟩:=raw_choice_eval20 P code.toGeometryCode20 G s v w
  obtain ⟨tb,eb,bb⟩:=degree_eval20 P code.h0 code.h14 code.h20 code.h21 code.h100 code.h101 G s hs he r.b
  obtain ⟨ta,ea,ba⟩:=degree_eval20 P code.h0 code.h14 code.h20 code.h21 code.h100 code.h101 G s hs he r.a
  have ar:Evals P env0 [.var 0,.var 1] [pairVal (indexPair (v,w)),graphContext20 G s] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have ab:Evals P envR [.fst (.var 2),.fst (.snd (.var 2)),.fst (.snd (.snd (.var 0))),.snd (.snd (.var 2))]
      [edgesVal G,stateVal s,.nat r.b.val,.nat n] 23 :=
    (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.snd (Eval.snd (Eval.var rfl))) (Evals.nil _)))))
  have aa:Evals P envB [.fst (.var 3),.fst (.snd (.var 3)),.fst (.snd (.var 1)),.snd (.snd (.var 3))]
      [edgesVal G,stateVal s,.nat r.a.val,.nat n] 26 :=
    (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.snd (Eval.snd (Eval.var rfl))) (Evals.nil _)))))
  have cmp : Eval P envA (.bin .le (.var 1) (.var 0)) (.nat (evalOp .le db da))
      (3+scalarCost .le db da) :=
    Eval.bin .le (Eval.var rfl) (Eval.var rfl)
  have rev : Eval P envA reverseRouteBody20 (routeVal20 (reverse r)) 27 :=
    (Eval.pair (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Eval.pair (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Eval.pair (Eval.fst (Eval.snd (Eval.var rfl))) (Eval.pair (Eval.fst (Eval.var rfl)) (Eval.nil _)))))
  have choice : BoundedRun P envA (.ite (.bin .le (.var 1) (.var 0)) (.var 2) reverseRouteBody20)
      (routeVal20 (oriented19 G s (v,w)).1) (scalarCost .le db da+40) := by
    by_cases h : db≤da
    · have cmp' : Eval P envA (.bin .le (.var 1) (.var 0)) (.nat 1) (3+scalarCost .le db da) := by
        simpa only [evalOp,if_pos h] using cmp
      have value : (oriented19 G s (v,w)).1=r := by
        simp [oriented19,le19,natOp19,evalOp,r,db,da,h]
      rw [value]
      refine ⟨3+scalarCost .le db da+3+Nat.size 1+1,?_,by simp;omega⟩
      exact Eval.ite_pos (no:=reverseRouteBody20) (by decide) cmp' (Eval.var (i:=2) rfl)
    · have cmp' : Eval P envA (.bin .le (.var 1) (.var 0)) (.nat 0) (3+scalarCost .le db da) := by
        simpa only [evalOp,if_neg h] using cmp
      have value : (oriented19 G s (v,w)).1=reverse r := by
        simp [oriented19,le19,natOp19,evalOp,r,db,da,h]
      rw [value]
      exact ⟨3+scalarCost .le db da+27+1,Eval.ite_zero (yes:=.var 2) cmp' rev,by omega⟩
  obtain ⟨tc,ec,bc⟩:=choice
  have all:=Eval.letE (Eval.call ar code.h9819 er)
    (Eval.letE (Eval.call ab code.h22 eb) (Eval.letE (Eval.call aa code.h22 ea) ec))
  refine ⟨6+tr+P.length+1+(23+tb+P.length+1+(26+ta+P.length+1+tc+1)+1)+1,all,?_⟩
  have dbound : db≤n := by dsimp only [db];rw [degree_value19];exact IntegerWeights18.degree_bound18 G s r.b
  have abound : da≤n := by dsimp only [da];rw [degree_value19];exact IntegerWeights18.degree_bound18 G s r.a
  have fee : scalarCost .le db da≤scalarCeiling (n+3) := by
    apply scalarCost_bound <;> (try simp only [evalOp])
    · omega
    · omega
    · split <;> omega
  unfold orientedRAMBudget20
  nlinarith

end SmallDiameterColoring.D3C65.GeometryRAM20
