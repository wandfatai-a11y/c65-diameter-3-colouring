import SmallDiameterColoring.C65GeometryPairs20

namespace SmallDiameterColoring.D3C65.GeometryRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19 SamplingRAM20
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def pathContext20 {n : Nat} (G : EGraph n) (s : State n) (v u : Fin n) : Value :=
  .pair (edgesVal G) (.pair (stateVal s) (.pair (.nat v.val) (.nat u.val)))

def radiusWitness20 {n : Nat} (G : EGraph n) (s : State n) (v u x : Fin n) : Costed.Run Bool :=
  let t:=ternary19 s x
  let a:=edge19 G v x
  let b:=edge19 G x u
  (t.1&&a.1&&b.1,t.2+a.2+b.2+3)

def radiusWitnessBody20 : Expr :=
  .letE (.call 9400 [.fst (.snd (.var 1)),.var 0])
    (.letE (.call 9800 [.fst (.var 2),.fst (.snd (.snd (.var 2))),.var 1])
      (.letE (.call 9800 [.fst (.var 3),.var 2,.snd (.snd (.snd (.var 3)))])
        (andExpr (.var 2) (andExpr (.var 1) (.var 0)))))

def witnessFactor20 (P : Program) (n : Nat) : Nat :=
  ternaryFactor20 P n+edgeFactor20 P n+10*P.length+1000

theorem radius_witness_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h9400 : lookup P 9400=some Ordinary19.ternaryBody19) (h9800 : lookup P 9800=some edgeBody20)
    (G : EGraph n) (s : State n) (v u x : Fin n) :
    BoundedRun P [.nat x.val,pathContext20 G s v u] radiusWitnessBody20
      (boolVal (radiusWitness20 G s v u x).1) (witnessFactor20 P n*(radiusWitness20 G s v u x).2) := by
  let T:=(ternary19 s x).1
  let A:=(edge19 G v x).1
  let B:=(edge19 G x u).1
  let env0:=[Value.nat x.val,pathContext20 G s v u]
  let envT:=boolVal T::env0
  let envA:=boolVal A::envT
  let envB:=boolVal B::envA
  obtain ⟨tt,ht,hT⟩:=ternary_eval20 P h0 s x
  obtain ⟨ta,ha,hA⟩:=edge_eval20 P h0 G v x
  obtain ⟨tb,hb,hB⟩:=edge_eval20 P h0 G x u
  have argT : Evals P env0 [.fst (.snd (.var 1)),.var 0] [stateVal s,.nat x.val] 8 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have argA : Evals P envT [.fst (.var 2),.fst (.snd (.snd (.var 2))),.var 1]
      [edgesVal G,.nat v.val,.nat x.val] 16 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
      (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have argB : Evals P envA [.fst (.var 3),.var 2,.snd (.snd (.snd (.var 3)))]
      [edgesVal G,.nat x.val,.nat u.val] 19 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.nil _)))
  have eT : BoundedRun P envB (.var 2) (boolVal T) 3 := ⟨_,Eval.var rfl,le_rfl⟩
  have eA : BoundedRun P envB (.var 1) (boolVal A) 2 := ⟨_,Eval.var rfl,le_rfl⟩
  have eB : BoundedRun P envB (.var 0) (boolVal B) 1 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨t,h,hR⟩:=and_eval20 eT (and_eval20 eA eB)
  have all:=Eval.letE (Eval.call argT h9400 ht) (Eval.letE (Eval.call argA h9800 ha)
    (Eval.letE (Eval.call argB h9800 hb) h))
  refine ⟨8+tt+P.length+1+(16+ta+P.length+1+(19+tb+P.length+1+t+1)+1)+1,?_,?_⟩
  · simpa only [radiusWitnessBody20,radiusWitness20,T,A,B,Bool.and_assoc] using all
  · unfold witnessFactor20 radiusWitness20
    dsimp only
    nlinarith

def radiusFilterBody20 : Expr := filterLoopBody 9811 9810

def witnessBudget20 (n L e : Nat) : Nat := ternaryBudget19 n L+2*edgeBudget19 n e+3

theorem witness_budget20 {n : Nat} (G : EGraph n) (s : State n) (v u x : Fin n) :
    (radiusWitness20 G s v u x).2≤witnessBudget20 n s.length G.edges.length := by
  have a:=ternary_bound19 s x
  have b:=edge_bound19 G v x
  have c:=edge_bound19 G x u
  unfold radiusWitness20 witnessBudget20
  dsimp only
  omega

theorem radius_filter_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h9400 : lookup P 9400=some Ordinary19.ternaryBody19) (h9800 : lookup P 9800=some edgeBody20)
    (h9810 : lookup P 9810=some radiusWitnessBody20) (h9811 : lookup P 9811=some radiusFilterBody20)
    (G : EGraph n) (s : State n) (v u : Fin n) (xs : List (Fin n)) :
    BoundedRun P [natsVal (xs.map Fin.val),pathContext20 G s v u] radiusFilterBody20
      (natsVal ((Costed.filterM (radiusWitness20 G s v u) xs).1.map Fin.val))
      (loopFactor P (witnessFactor20 P n)*(xs.length*(witnessBudget20 n s.length G.edges.length+4)+1)) := by
  obtain ⟨t,ev,bt⟩:=filter_loop_execution P 9811 9810 radiusWitnessBody20 h9811 h9810
    (fun x : Fin n => Value.nat x.val) (radiusWitness20 G s v u) xs (pathContext20 G s v u)
    (witnessFactor20 P n) (by intro x hx;exact radius_witness_eval20 P h0 h9400 h9800 G s v u x)
  have cost:=Costed.filterM_bound (radiusWitness20 G s v u) xs
    (witnessBudget20 n s.length G.edges.length) (by intro x hx;exact witness_budget20 G s v u x)
  exact ⟨t,by simpa only [radiusFilterBody20,natsVal,List.map_map,Function.comp_def] using ev,
    bt.trans (Nat.mul_le_mul_left _ cost)⟩

end SmallDiameterColoring.D3C65.GeometryRAM20
