import SmallDiameterColoring.C65GeometryRadiusTop20

namespace SmallDiameterColoring.D3C65.GeometryRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19 SamplingRAM20
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def interiorAdapterBody20 : Expr := .call 9801
  [.fst (.var 1),.fst (.snd (.var 1)),.fst (.snd (.snd (.var 1))),.snd (.snd (.snd (.var 1))),
    .fst (.var 0),.snd (.var 0)]
def interiorFilterBody20 : Expr := filterLoopBody 9814 9813

def interiorAdapterFactor20 (P : Program) (n : Nat) : Nat := interiorFactor20 P n+P.length+50

theorem interior_adapter_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h9400 : lookup P 9400=some Ordinary19.ternaryBody19) (h9800 : lookup P 9800=some edgeBody20)
    (h9801 : lookup P 9801=some interiorBody20) (G : EGraph n) (s : State n) (e ab : Fin n×Fin n) :
    BoundedRun P [pairVal (indexPair ab),pathContext20 G s e.1 e.2] interiorAdapterBody20
      (boolVal (interior19 G s e ab).1) (interiorAdapterFactor20 P n*(interior19 G s e ab).2) := by
  obtain ⟨t,ev,bt⟩:=interior_eval20 P h0 h9400 h9800 G s e.1 e.2 ab.1 ab.2
  have args : Evals P [pairVal (indexPair ab),pathContext20 G s e.1 e.2]
    [.fst (.var 1),.fst (.snd (.var 1)),.fst (.snd (.snd (.var 1))),.snd (.snd (.snd (.var 1))),
      .fst (.var 0),.snd (.var 0)]
    [edgesVal G,stateVal s,.nat e.1.val,.nat e.2.val,.nat ab.1.val,.nat ab.2.val] 28 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
        (Evals.cons (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))
          (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))))))
  have positive : 1≤(interior19 G s e ab).2 := by dsimp only [interior19];omega
  refine ⟨28+t+P.length+1,Eval.call args h9801 ev,?_⟩
  unfold interiorAdapterFactor20
  nlinarith

theorem interior_filter_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h9400 : lookup P 9400=some Ordinary19.ternaryBody19) (h9800 : lookup P 9800=some edgeBody20)
    (h9801 : lookup P 9801=some interiorBody20) (h9813 : lookup P 9813=some interiorAdapterBody20)
    (h9814 : lookup P 9814=some interiorFilterBody20) (G : EGraph n) (s : State n)
    (e : Fin n×Fin n) (xs : List (Fin n×Fin n)) :
    BoundedRun P [pairsVal (xs.map indexPair),pathContext20 G s e.1 e.2] interiorFilterBody20
      (pairsVal ((Costed.filterM (interior19 G s e) xs).1.map indexPair))
      (loopFactor P (interiorAdapterFactor20 P n)*(xs.length*(interiorBudget19 n s.length G.edges.length+4)+1)) := by
  obtain ⟨t,ev,bt⟩:=filter_loop_execution P 9814 9813 interiorAdapterBody20 h9814 h9813
    (fun ab : Fin n×Fin n => pairVal (indexPair ab)) (interior19 G s e) xs
    (pathContext20 G s e.1 e.2) (interiorAdapterFactor20 P n)
    (by intro ab hab;exact interior_adapter_eval20 P h0 h9400 h9800 h9801 G s e ab)
  have bound:=Costed.filterM_bound (interior19 G s e) xs (interiorBudget19 n s.length G.edges.length)
    (by intro ab hab;exact interior_bound19 G s e ab)
  exact ⟨t,by simpa only [interiorFilterBody20,pairsVal,List.map_map,Function.comp_def] using ev,
    bt.trans (Nat.mul_le_mul_left _ bound)⟩

def negateBody20 (e : Expr) : Expr := .ite e (.lit 0) (.lit 1)

theorem negate_eval20 {P : Program} {env : List Value} {e : Expr} {b : Bool} {T : Nat}
    (run : BoundedRun P env e (boolVal b) T) :
    BoundedRun P env (negateBody20 e) (boolVal (!b)) (T+4) := by
  obtain ⟨t,ev,bt⟩:=run
  cases b with
  | false => exact ⟨_,Eval.ite_zero (yes:=.lit 0) ev (Eval.lit env 1),by simp;omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=.lit 1) (by decide) ev (Eval.lit env 0),by simp;omega⟩

def exactThreeBody20 : Expr :=
  .letE (.call 9806 [.var 4])
    (.letE (.call 9814 [.var 0,.pair (.var 1) (.pair (.var 2) (.pair (.var 3) (.var 4)))])
      (andExpr (negateBody20 (.call 9812 [.var 2,.var 3,.var 4,.var 5,.var 6]))
        (.ite (.isnil (.var 0)) (.lit 0) (.lit 1))))

def pairsRAMBudget20 (P : Program) (n : Nat) : Nat :=
  rangeTime P n+pairFactor20 P*pairsBudget19 n+2*P.length+20

def exactRAMBudget20 (P : Program) (n L e : Nat) : Nat :=
  pairsRAMBudget20 P n+loopFactor P (interiorAdapterFactor20 P n)*(n*n*(interiorBudget19 n L e+4)+1)+
    radiusRAMBudget20 P n L e+3*P.length+200

structure GeometryCode20 (P : Program) : Prop where
  h0 : lookup P 0=some memPairBody
  h100 : lookup P 100=some appendBody
  h101 : lookup P 101=some rangeBody
  h9400 : lookup P 9400=some Ordinary19.ternaryBody19
  h9800 : lookup P 9800=some edgeBody20
  h9801 : lookup P 9801=some interiorBody20
  h9802 : lookup P 9802=some pairMakeBody20
  h9803 : lookup P 9803=some pairMapBody20
  h9804 : lookup P 9804=some pairRowBody20
  h9805 : lookup P 9805=some pairFlatBody20
  h9806 : lookup P 9806=some allPairsBody20
  h9810 : lookup P 9810=some radiusWitnessBody20
  h9811 : lookup P 9811=some radiusFilterBody20
  h9812 : lookup P 9812=some radiusBody20
  h9813 : lookup P 9813=some interiorAdapterBody20
  h9814 : lookup P 9814=some interiorFilterBody20

theorem exact_three_eval20 {n : Nat} (P : Program) (code : GeometryCode20 P)
    (G : EGraph n) (s : State n) (v w : Fin n) :
    BoundedRun P [edgesVal G,stateVal s,.nat v.val,.nat w.val,.nat n] exactThreeBody20
      (boolVal (exactThree19 G s v w).1) (exactRAMBudget20 P n s.length G.edges.length) := by
  let xs:=(allPairs19 n).1
  let kept:=(Costed.filterM (interior19 G s (v,w)) xs).1
  let env0:=[edgesVal G,stateVal s,.nat v.val,.nat w.val,.nat n]
  let env1:=pairsVal (xs.map indexPair)::env0
  let env2:=pairsVal (kept.map indexPair)::env1
  obtain ⟨tp,ep,bp⟩:=all_pairs_eval20 (n:=n) P code.h100 code.h101 code.h9802 code.h9803 code.h9804 code.h9805
  obtain ⟨tf,ef,bf⟩:=interior_filter_eval20 P code.h0 code.h9400 code.h9800 code.h9801 code.h9813 code.h9814 G s (v,w) xs
  obtain ⟨tr,er,br⟩:=radius_eval20 P code.h0 code.h100 code.h101 code.h9400 code.h9800 code.h9810 code.h9811 G s v w
  have ap : Evals P env0 [.var 4] [.nat n] 7 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have af : Evals P env1 [.var 0,.pair (.var 1) (.pair (.var 2) (.pair (.var 3) (.var 4)))]
      [pairsVal (xs.map indexPair),pathContext20 G s v w] 21 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.var rfl)))) (Evals.nil _))
  have ar : Evals P env2 [.var 2,.var 3,.var 4,.var 5,.var 6]
      [edgesVal G,stateVal s,.nat v.val,.nat w.val,.nat n] 31 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
  have radius : BoundedRun P env2 (.call 9812 [.var 2,.var 3,.var 4,.var 5,.var 6])
      (boolVal (radius19 G s v w).1) (radiusRAMBudget20 P n s.length G.edges.length+P.length+32) :=
    ⟨31+tr+P.length+1,Eval.call ar code.h9812 er,by omega⟩
  have nonempty : BoundedRun P env2 (.ite (.isnil (.var 0)) (.lit 0) (.lit 1))
      (boolVal (any19 (interior19 G s (v,w)) xs).1) 5 := by
    have same : (!((kept.map indexPair).map pairVal).isEmpty)=(any19 (interior19 G s (v,w)) xs).1 := by
      have empty : ((kept.map indexPair).map pairVal).isEmpty=kept.isEmpty := by cases kept <;> rfl
      rw [empty]
      exact nonempty_filter20 (interior19 G s (v,w)) xs
    refine ⟨5,?_,le_rfl⟩
    simpa only [env2,pairsVal,same] using nonempty_eval20 P ((kept.map indexPair).map pairVal) env1
  obtain ⟨t,ev,bt⟩:=and_eval20 (negate_eval20 radius) nonempty
  have all:=Eval.letE (Eval.call ap code.h9806 ep) (Eval.letE (Eval.call af code.h9814 ef) ev)
  refine ⟨7+tp+P.length+1+(21+tf+P.length+1+t+1)+1,?_,?_⟩
  · simpa only [exactThreeBody20,exactThree19,xs] using all
  · have pc:=all_pairs_bound19 n
    have pp:=bp.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left (pairFactor20 P) pc) (rangeTime P n)) (2*P.length)) 20)
    have count : xs.length=n*n := by
      dsimp only [xs]
      rw [all_pairs_value19,SmallDiameterColoring.C65.Geometry17.allPairs_length]
    rw [count] at bf
    unfold exactRAMBudget20 pairsRAMBudget20
    nlinarith

end SmallDiameterColoring.D3C65.GeometryRAM20
