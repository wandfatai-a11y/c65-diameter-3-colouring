import SmallDiameterColoring.C65SamplingQueries20

namespace SmallDiameterColoring.D3C65.GeometryRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SamplingCost19 SamplingRAM20
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def edgeBody20 : Expr := .call 0 [.pair (.var 1) (.var 2),.var 0]
def edgeFactor20 (P : Program) (n : Nat) : Nat := memFactor P (2*n+3)+P.length+30

theorem edge_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (G : EGraph n) (u v : Fin n) :
    BoundedRun P [edgesVal G,.nat u.val,.nat v.val] edgeBody20
      (boolVal (edge19 G u v).1) (edgeFactor20 P n*(edge19 G u v).2) := by
  obtain ⟨t,ev,bound⟩:=memPair_body_execution P h0 (indexPair (u,v)) (G.edges.map indexPair) (2*n+3)
    (by have:=u.isLt;have:=v.isLt;dsimp [indexPair];omega)
    (by intro x hx;obtain ⟨e,he,rfl⟩:=List.mem_map.mp hx
        have:=e.1.isLt;have:=e.2.isLt;dsimp [indexPair];omega)
  rw [memC_indexPair] at ev bound
  have same : (memC (u,v) G.edges).1=(pairMem19 (u,v) G.edges).1 := by
    apply Bool.eq_iff_iff.mpr
    simp only [memC_result,pair_mem_value19,decide_eq_true_eq]
  rw [same] at ev
  have args : Evals P [edgesVal G,.nat u.val,.nat v.val]
      [.pair (.var 1) (.var 2),.var 0] [pairVal (indexPair (u,v)),edgesVal G] 10 :=
    Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl))
      (Evals.cons (Eval.var rfl) (Evals.nil _))
  have dominated:=Nat.mul_le_mul_left (memFactor P (2*n+3)) (pair_counter_dominates20 (u,v) G.edges)
  have positive:=pair_counter_positive20 (u,v) G.edges
  refine ⟨10+t+P.length+1,Eval.call args h0 ev,?_⟩
  unfold edgeFactor20 edge19
  nlinarith

/-- Both endpoint domains and all three edges are evaluated before the final
    Boolean conjunction; no host callback is executed by this expression. -/
def interiorBody20 : Expr :=
  .letE (.call 9400 [.var 1,.var 4])
    (.letE (.call 9400 [.var 2,.var 6])
      (.letE (.call 9800 [.var 2,.var 4,.var 6])
        (.letE (.call 9800 [.var 3,.var 7,.var 8])
          (.letE (.call 9800 [.var 4,.var 9,.var 7])
            (andExpr (.var 4) (andExpr (.var 3) (andExpr (.var 2) (andExpr (.var 1) (.var 0))))))))

)

def interiorFactor20 (P : Program) (n : Nat) : Nat :=
  ternaryFactor20 P n+edgeFactor20 P n+10*P.length+1000

theorem interior_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h9400 : lookup P 9400=some Ordinary19.ternaryBody19)
    (h9800 : lookup P 9800=some edgeBody20)
    (G : EGraph n) (s : State n) (v w a b : Fin n) :
    BoundedRun P [edgesVal G,stateVal s,.nat v.val,.nat w.val,.nat a.val,.nat b.val]
      interiorBody20 (boolVal (interior19 G s (v,w) (a,b)).1)
      (interiorFactor20 P n*(interior19 G s (v,w) (a,b)).2) := by
  let A:=(ternary19 s a).1
  let B:=(ternary19 s b).1
  let X:=(edge19 G v a).1
  let Y:=(edge19 G a b).1
  let Z:=(edge19 G b w).1
  let env0:=[edgesVal G,stateVal s,.nat v.val,.nat w.val,.nat a.val,.nat b.val]
  let envA:=boolVal A::env0
  let envB:=boolVal B::envA
  let envX:=boolVal X::envB
  let envY:=boolVal Y::envX
  let envZ:=boolVal Z::envY
  obtain ⟨ta,ha,hA⟩:=ternary_eval20 P h0 s a
  obtain ⟨tb,hb,hB⟩:=ternary_eval20 P h0 s b
  obtain ⟨tx,hx,hX⟩:=edge_eval20 P h0 G v a
  obtain ⟨ty,hy,hY⟩:=edge_eval20 P h0 G a b
  obtain ⟨tz,hz,hZ⟩:=edge_eval20 P h0 G b w
  have argA : Evals P env0 [.var 1,.var 4] [stateVal s,.nat a.val] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have argB : Evals P envA [.var 2,.var 6] [stateVal s,.nat b.val] 13 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have argX : Evals P envB [.var 2,.var 4,.var 6] [edgesVal G,.nat v.val,.nat a.val] 19 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have argY : Evals P envX [.var 3,.var 7,.var 8] [edgesVal G,.nat a.val,.nat b.val] 25 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have argZ : Evals P envY [.var 4,.var 9,.var 7] [edgesVal G,.nat b.val,.nat w.val] 27 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have eA:BoundedRun P envZ (.var 4) (boolVal A) 5 := ⟨_,Eval.var rfl,le_rfl⟩
  have eB:BoundedRun P envZ (.var 3) (boolVal B) 4 := ⟨_,Eval.var rfl,le_rfl⟩
  have eX:BoundedRun P envZ (.var 2) (boolVal X) 3 := ⟨_,Eval.var rfl,le_rfl⟩
  have eY:BoundedRun P envZ (.var 1) (boolVal Y) 2 := ⟨_,Eval.var rfl,le_rfl⟩
  have eZ:BoundedRun P envZ (.var 0) (boolVal Z) 1 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨t,h,hT⟩:=and_eval20 eA (and_eval20 eB (and_eval20 eX (and_eval20 eY eZ)))
  have all:=Eval.letE (Eval.call argA h9400 ha) (Eval.letE (Eval.call argB h9400 hb)
    (Eval.letE (Eval.call argX h9800 hx) (Eval.letE (Eval.call argY h9800 hy)
      (Eval.letE (Eval.call argZ h9800 hz) h))))
  refine ⟨10+ta+P.length+1+(13+tb+P.length+1+(19+tx+P.length+1+
    (25+ty+P.length+1+(27+tz+P.length+1+t+1)+1)+1)+1)+1,?_,?_⟩
  · simpa only [interiorBody20,interior19,A,B,X,Y,Z,Bool.and_assoc] using all
  · unfold interiorFactor20 interior19
    dsimp only
    nlinarith

end SmallDiameterColoring.D3C65.GeometryRAM20
