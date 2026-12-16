import SmallDiameterColoring.C65GeometryRadius20

namespace SmallDiameterColoring.D3C65.GeometryRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SamplingCost19 SamplingRAM20
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def orBody20 (a b : Expr) : Expr := .ite a (.lit 1) b

theorem or_bound20 {P : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun P env a (boolVal x) A) (hb : BoundedRun P env b (boolVal y) B) :
    BoundedRun P env (orBody20 a b) (boolVal (x||y)) (A+B+6) := by
  obtain ⟨ta,ea,ba⟩:=ha
  obtain ⟨tb,eb,bb⟩:=hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=.lit 1) ea eb,by omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=b) (by decide) ea (Eval.lit env 1),by simp;omega⟩

theorem nonempty_eval20 (P : Program) (xs : List Value) (rest : List Value) :
    Eval P (listVal xs::rest) (.ite (.isnil (.var 0)) (.lit 0) (.lit 1))
      (boolVal (!xs.isEmpty)) 5 := by
  cases xs with
  | nil => simpa [listVal,boolVal,Nat.size_one,Nat.size_zero] using (Eval.ite_pos (no:=.lit 1) (by decide : (1:Nat)≠0)
      (Eval.isnil_nil (Eval.var (p:=P) (env:=Value.nil::rest) (i:=0) rfl)) (Eval.lit _ 0))
  | cons x xs => simpa [listVal,boolVal,Nat.size_one,Nat.size_zero] using (Eval.ite_zero (yes:=.lit 0)
      (Eval.isnil_pair (Eval.var (p:=P) (env:=Value.pair x (listVal xs)::rest) (i:=0) rfl)) (Eval.lit _ 1))

theorem nonempty_filter20 (f : α → Costed.Run Bool) (xs : List α) :
    (!(Costed.filterM f xs).1.isEmpty)=(any19 f xs).1 := by
  simp only [Costed.filterM_value,any_value19]
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (f x).1 <;> simp_all [List.filter_cons,List.any_cons]

def radiusBody20 : Expr :=
  .letE (.call 101 [.var 4])
    (.letE (.call 9811 [.var 0,.pair (.var 1) (.pair (.var 2) (.pair (.var 3) (.var 4)))])
      (orBody20 (.bin .eq (.var 5) (.var 4))
        (orBody20 (.call 9800 [.var 2,.var 4,.var 5])
          (.ite (.isnil (.var 0)) (.lit 0) (.lit 1)))))

def radiusRAMBudget20 (P : Program) (n L e : Nat) : Nat :=
  rangeTime P n+loopFactor P (witnessFactor20 P n)*(n*(witnessBudget20 n L e+4)+1)+
    edgeFactor20 P n*edgeBudget19 n e+scalarCeiling (n+3)+3*P.length+200

theorem radius_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h100 : lookup P 100=some appendBody) (h101 : lookup P 101=some rangeBody)
    (h9400 : lookup P 9400=some Ordinary19.ternaryBody19) (h9800 : lookup P 9800=some edgeBody20)
    (h9810 : lookup P 9810=some radiusWitnessBody20) (h9811 : lookup P 9811=some radiusFilterBody20)
    (G : EGraph n) (s : State n) (v u : Fin n) :
    BoundedRun P [edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat n] radiusBody20
      (boolVal (radius19 G s v u).1) (radiusRAMBudget20 P n s.length G.edges.length) := by
  let vs:=List.finRange n
  let kept:=(Costed.filterM (radiusWitness20 G s v u) vs).1
  let env0:=[edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat n]
  let env1:=natsVal (vs.map Fin.val)::env0
  let env2:=natsVal (kept.map Fin.val)::env1
  have range : Eval P [.nat n] rangeBody (natsVal (vs.map Fin.val)) (rangeTime P n) := by
    simpa only [vs,List.map_coe_finRange,natsVal] using range_body_execution P h100 h101 n
  obtain ⟨tf,ef,bf⟩:=radius_filter_eval20 P h0 h9400 h9800 h9810 h9811 G s v u vs
  have ar:Evals P env0 [.var 4] [.nat n] 7 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have af:Evals P env1 [.var 0,.pair (.var 1) (.pair (.var 2) (.pair (.var 3) (.var 4)))]
      [natsVal (vs.map Fin.val),pathContext20 G s v u] 21 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.var rfl)))) (Evals.nil _))
  have eq : BoundedRun P env2 (.bin .eq (.var 5) (.var 4)) (boolVal (eq19 u.val v.val).1)
      (11+scalarCost .eq u.val v.val) := by
    refine ⟨11+scalarCost .eq u.val v.val,?_,le_rfl⟩
    simpa [eq19,boolVal,evalOp] using Eval.bin .eq (Eval.var (p:=P) (env:=env2) (i:=5) rfl)
      (Eval.var (p:=P) (env:=env2) (i:=4) rfl)
  obtain ⟨te,ee,be⟩:=edge_eval20 P h0 G v u
  have ae:Evals P env2 [.var 2,.var 4,.var 5] [edgesVal G,.nat v.val,.nat u.val] 18 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have edge : BoundedRun P env2 (.call 9800 [.var 2,.var 4,.var 5]) (boolVal (edge19 G v u).1)
      (edgeFactor20 P n*(edge19 G v u).2+P.length+19) :=
    ⟨18+te+P.length+1,Eval.call ae h9800 ee,by omega⟩
  have nonempty : BoundedRun P env2 (.ite (.isnil (.var 0)) (.lit 0) (.lit 1))
      (boolVal (any19 (radiusWitness20 G s v u) vs).1) 5 := by
    refine ⟨5,?_,le_rfl⟩
    have run:=nonempty_eval20 P ((kept.map Fin.val).map Value.nat) env1
    have same : (!((kept.map Fin.val).map Value.nat).isEmpty)=(any19 (radiusWitness20 G s v u) vs).1 := by
      have empty : ((kept.map Fin.val).map Value.nat).isEmpty=kept.isEmpty := by cases kept <;> rfl
      rw [empty]
      exact nonempty_filter20 (radiusWitness20 G s v u) vs
    simpa only [env2,natsVal,same] using run
  obtain ⟨tb,eb,bb⟩:=or_bound20 eq (or_bound20 edge nonempty)
  have all:=Eval.letE (Eval.call ar h101 range) (Eval.letE (Eval.call af h9811 ef) eb)
  refine ⟨7+rangeTime P n+P.length+1+(21+tf+P.length+1+tb+1)+1,?_,?_⟩
  · simpa only [radiusBody20,radius19,rangeFin19,radiusWitness20,vs,Bool.or_assoc] using all
  · have e:=edge_bound19 G v u
    have eqfee : scalarCost .eq u.val v.val≤scalarCeiling (n+3) := by
      apply scalarCost_bound <;> (try simp only [evalOp])
      · have:=u.isLt;omega
      · have:=v.isLt;omega
      · split <;> omega
    simp only [vs,List.length_finRange] at bf
    unfold radiusRAMBudget20
    nlinarith

end SmallDiameterColoring.D3C65.GeometryRAM20
