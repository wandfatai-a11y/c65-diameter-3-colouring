import SmallDiameterColoring.C65OrdinaryB4Count19
import SmallDiameterColoring.C65GeometrySelected20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15
open Ordinary19 SamplingCost19 SamplingRAM20 GeometryRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

structure B4Code20 (P : Program) : Prop where
  h0 : lookup P 0=some memPairBody
  h14 : lookup P 14=some muScanBody
  h20 : lookup P 20=some ternaryBody15
  h100 : lookup P 100=some appendBody
  h101 : lookup P 101=some rangeBody
  h9400 : lookup P 9400=some Ordinary19.ternaryBody19
  h9800 : lookup P 9800=some edgeBody20
  h9802 : lookup P 9802=some pairMakeBody20
  h9803 : lookup P 9803=some pairMapBody20
  h9804 : lookup P 9804=some pairRowBody20
  h9805 : lookup P 9805=some pairFlatBody20
  h9806 : lookup P 9806=some allPairsBody20
  h9200 : lookup P 9200=some b4EdgeBody19
  h9201 : lookup P 9201=some b4ExistsBody19
  h9202 : lookup P 9202=some b4DestinationBody19
  h9203 : lookup P 9203=some b4CountScanBody19
  h9204 : lookup P 9204=some b4CountBody19

theorem b4_count_generic_eval20 {n : Nat} (P : Program) (code : B4Code20 P)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v z : Fin n) :
    BoundedRun P [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n]
      b4CountBody19 (.nat (b4Count G s v z)) (b4CountTime19 P n) := by
  let vs:=List.finRange n
  let env0:=[edgesVal G,stateVal s,Value.nat v.val,Value.nat z.val,Value.nat n]
  let env1:=natsVal (vs.map Fin.val)::env0
  have range : Eval P [.nat n] rangeBody (natsVal (vs.map Fin.val)) (rangeTime P n) := by
    simpa only [vs,natsVal,List.map_coe_finRange] using range_body_execution P code.h100 code.h101 n
  have ar:Evals P env0 [.var 4] [.nat n] 7 := Evals.cons (Eval.var rfl) (Evals.nil _)
  obtain ⟨t,ev,bt⟩:=b4_count_scan_execution19 P code.h0 code.h14 code.h20 code.h100 code.h101
    code.h9200 code.h9201 code.h9202 code.h9203 G s hs he v z vs (by simp [vs])
  have ac:Evals P env1 [.var 1,.var 2,.var 3,.var 4,.var 0,.var 5]
      [edgesVal G,stateVal s,.nat v.val,.nat z.val,natsVal (vs.map Fin.val),.nat n] 28 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))))
  refine ⟨7+rangeTime P n+P.length+1+(28+t+P.length+1)+1,?_,?_⟩
  · simpa only [b4CountBody19,b4Count,vs] using Eval.letE (Eval.call ar code.h101 range) (Eval.call ac code.h9203 ev)
  · simp only [vs,List.length_finRange] at bt
    unfold b4CountTime19
    omega

def b4EligibleBool20 {n : Nat} (G : EGraph n) (s : State n) (d e : Nat) (v z : Fin n) : Bool :=
  decide (Ternary s v ∧ Ternary s z ∧ v≠z ∧ (if G.graph.Adj v z then d else e)≤b4Count G s v z)

def b4EligibleBody20 : Expr :=
  .letE (.call 9400 [.var 1,.var 2])
    (.letE (.call 9400 [.var 2,.var 4])
      (.letE (.call 9204 [.var 2,.var 3,.var 4,.var 5,.var 8])
        (.letE (.ite (.call 9800 [.var 3,.var 5,.var 6]) (.var 7) (.var 8))
          (.letE (.bin .le (.var 0) (.var 1))
            (andExpr (.var 4) (andExpr (.var 3)
              (andExpr (negateBody20 (.bin .eq (.var 7) (.var 8))) (.var 0))))))))

def b4EligibleTime20 (P : Program) (n L e d t : Nat) : Nat :=
  2*ternaryFactor20 P n*ternaryBudget19 n L+b4CountTime19 P n+
    edgeFactor20 P n*edgeBudget19 n e+thresholdTariff15 n d+thresholdTariff15 n t+
    scalarCeiling (n+3)+10*P.length+2000

theorem b4_eligible_eval20 {n : Nat} (P : Program) (code : B4Code20 P)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v z : Fin n) (d e : Nat) :
    BoundedRun P [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat d,.nat e,.nat n] b4EligibleBody20
      (boolVal (b4EligibleBool20 G s d e v z)) (b4EligibleTime20 P n s.length G.edges.length d e) := by
  let A:=(SamplingCost19.ternary19 s v).1
  let B:=(SamplingCost19.ternary19 s z).1
  let C:=b4Count G s v z
  let H:=if (edge19 G v z).1 then d else e
  let Q:=decide (H≤C)
  let env0:=[edgesVal G,stateVal s,Value.nat v.val,Value.nat z.val,Value.nat d,Value.nat e,Value.nat n]
  let envA:=boolVal A::env0
  let envB:=boolVal B::envA
  let envC:=Value.nat C::envB
  let envH:=Value.nat H::envC
  let envQ:=boolVal Q::envH
  obtain ⟨ta,ea,ba⟩:=SamplingRAM20.ternary_eval20 P code.h0 s v
  obtain ⟨tb,eb,bb⟩:=SamplingRAM20.ternary_eval20 P code.h0 s z
  obtain ⟨tc,ec,bc⟩:=b4_count_generic_eval20 P code G s hs he v z
  obtain ⟨tx,ex,bx⟩:=edge_eval20 P code.h0 G v z
  have aa:Evals P env0 [.var 1,.var 2] [stateVal s,.nat v.val] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have ab:Evals P envA [.var 2,.var 4] [stateVal s,.nat z.val] 11 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have ac:Evals P envB [.var 2,.var 3,.var 4,.var 5,.var 8]
      [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n] 33 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
  have ax:Evals P envC [.var 3,.var 5,.var 6] [edgesVal G,.nat v.val,.nat z.val] 21 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have threshold : BoundedRun P envC (.ite (.call 9800 [.var 3,.var 5,.var 6]) (.var 7) (.var 8))
      (.nat H) (edgeFactor20 P n*(edge19 G v z).2+P.length+40) := by
    have run:=Eval.call ax code.h9800 ex
    cases h : (edge19 G v z).1 with
    | false =>
      rw [h] at run
      refine ⟨21+tx+P.length+1+9+1,?_,by omega⟩
      simpa [H,h,boolVal] using Eval.ite_zero (yes:=.var 7) run (Eval.var (p:=P) (env:=envC) (i:=8) rfl)
    | true =>
      rw [h] at run
      refine ⟨21+tx+P.length+1+8+Nat.size 1+1,?_,by simp;omega⟩
      simpa [H,h,boolVal] using Eval.ite_pos (no:=.var 8) (by decide:(1:Nat)≠0) run
        (Eval.var (p:=P) (env:=envC) (i:=7) rfl)
  obtain ⟨th,eh,bh⟩:=threshold
  have pass : Eval P envH (.bin .le (.var 0) (.var 1)) (boolVal Q) (3+scalarCost .le H C) := by
    simpa [Q,boolVal,evalOp] using Eval.bin .le (Eval.var (p:=P) (env:=envH) (i:=0) rfl)
      (Eval.var (p:=P) (env:=envH) (i:=1) rfl)
  have equal : BoundedRun P envQ (.bin .eq (.var 7) (.var 8)) (boolVal (decide (v.val=z.val)))
      (17+scalarCost .eq v.val z.val) := by
    refine ⟨17+scalarCost .eq v.val z.val,?_,le_rfl⟩
    simpa [boolVal,evalOp] using Eval.bin .eq (Eval.var (p:=P) (env:=envQ) (i:=7) rfl)
      (Eval.var (p:=P) (env:=envQ) (i:=8) rfl)
  have va:BoundedRun P envQ (.var 4) (boolVal A) 5 := ⟨_,Eval.var rfl,le_rfl⟩
  have vb:BoundedRun P envQ (.var 3) (boolVal B) 4 := ⟨_,Eval.var rfl,le_rfl⟩
  have vq:BoundedRun P envQ (.var 0) (boolVal Q) 1 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨t,ev,bt⟩:=and_eval20 va (and_eval20 vb (and_eval20 (negate_eval20 equal) vq))
  have value : (A&&(B&&((!decide (v.val=z.val))&&Q)))=b4EligibleBool20 G s d e v z := by
    apply Bool.eq_iff_iff.mpr
    simp [A,B,Q,H,C,b4EligibleBool20,SamplingCost19.ternary_value19,edge_value19,Fin.ext_iff]
  rw [value] at ev
  have all:=Eval.letE (Eval.call aa code.h9400 ea) (Eval.letE (Eval.call ab code.h9400 eb)
    (Eval.letE (Eval.call ac code.h9204 ec) (Eval.letE eh (Eval.letE pass ev))))
  refine ⟨8+ta+P.length+1+(11+tb+P.length+1+(33+tc+P.length+1+(th+(3+scalarCost .le H C+t+1)+1)+1)+1)+1,all,?_⟩
  have a:=SamplingCost19.ternary_bound19 s v
  have b:=SamplingCost19.ternary_bound19 s z
  have edge:=edge_bound19 G v z
  have small : C≤n := by unfold C b4Count;exact List.countP_le_length.trans (by simp)
  have hfee:=threshold_scalar_bound15 n H C small
  have hbound : thresholdTariff15 n H≤thresholdTariff15 n d+thresholdTariff15 n e := by
    dsimp only [H];split <;> omega
  have eqfee : scalarCost .eq v.val z.val≤scalarCeiling (n+3) := by
    apply scalarCost_bound <;> (try simp only [evalOp])
    · have:=v.isLt;omega
    · have:=z.isLt;omega
    · split <;> omega
  unfold b4EligibleTime20
  nlinarith

end SmallDiameterColoring.D3C65.Ordinary20
