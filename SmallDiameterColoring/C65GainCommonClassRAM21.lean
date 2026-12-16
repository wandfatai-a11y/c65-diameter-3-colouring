import SmallDiameterColoring.C65GainClassTargetsPrograms21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem class_head_and21 {P : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : Eval P env a (boolVal x) A) (hb : Eval P env b (boolVal y) B) :
    BoundedRun P env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=b) ha (Eval.lit env 0),by simp <;> omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=.lit 0) (by decide) ha hb,by simp <;> omega⟩

theorem common_class_execution21 {n : Nat} (s : Flat19 n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (x y a : Fin n) (h : Palette) :
    BoundedRun classTargetsProgram21 [.nat x.val,.nat y.val,.nat a.val,tripleValue20 (tripleOf20 h),pairsVal s.tables]
      commonClassBody21 (boolVal (commonClassTest21 s x y h a))
      (commonClassFee21 classTargetsProgram21 n s.tables.length) := by
  let P:=classTargetsProgram21
  let gx:=Phase18.preferred18 (decode19 s) x a
  let gy:=Phase18.preferred18 (decode19 s) y a
  let env0:=[Value.nat x.val,.nat y.val,.nat a.val,tripleValue20 (tripleOf20 h),pairsVal s.tables]
  let env1:=boolVal (strongAdjacency20 s x a)::env0
  let env2:=boolVal (strongAdjacency20 s y a)::env1
  let env3:=tripleValue20 (tripleOf20 gx)::env2
  let env4:=tripleValue20 (tripleOf20 gy)::env3
  let env5:=boolVal (relationTest21 gx gy h)::env4
  obtain ⟨tx,ex,px⟩:=class_adj_execution21 s bound x a
  obtain ⟨ty,ey,py⟩:=class_adj_execution21 s bound y a
  obtain ⟨tg,eg,pg⟩:=class_preferred_execution21 s bound x a
  obtain ⟨tk,ek,pk⟩:=class_preferred_execution21 s bound y a
  obtain ⟨tr,er,pr⟩:=class_relation_execution21 P rfl gx gy h
  have ax:Evals P env0 [.var 0,.var 2,.var 4] [.nat x.val,.nat a.val,pairsVal s.tables] 13 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env0)))
  have ay:Evals P env1 [.var 2,.var 3,.var 5] [.nat y.val,.nat a.val,pairsVal s.tables] 17 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1)))
  have ag:Evals P env2 [.var 2,.var 4,.var 6] [.nat x.val,.nat a.val,pairsVal s.tables] 19 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env2)))
  have ak:Evals P env3 [.var 4,.var 5,.var 7] [.nat y.val,.nat a.val,pairsVal s.tables] 23 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env3)))
  have ar:Evals P env4 [.var 1,.var 0,.var 7]
      [tripleValue20 (tripleOf20 gx),tripleValue20 (tripleOf20 gy),tripleValue20 (tripleOf20 h)] 15 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env4)))
  have cx:=Eval.call ax (show lookup P 9603=some adjacencyBody20 from rfl) ex
  have cy:=Eval.call ay (show lookup P 9603=some adjacencyBody20 from rfl) ey
  have cg:=Eval.call ag (show lookup P 9607=some preferredTotalBody20 from rfl) eg
  have ck:=Eval.call ak (show lookup P 9607=some preferredTotalBody20 from rfl) ek
  have cr:=Eval.call ar (show lookup P 11020=some classRelationBody21 from rfl) er
  obtain ⟨txy,exy,pxy⟩:=class_head_and21
    (Eval.var (p:=P) (env:=env5) (i:=4) (show env5[4]?=some (boolVal (strongAdjacency20 s x a)) from rfl))
    (Eval.var (p:=P) (env:=env5) (i:=3) (show env5[3]?=some (boolVal (strongAdjacency20 s y a)) from rfl))
  obtain ⟨tf,ef,pf⟩:=class_head_and21 exy
    (Eval.var (p:=P) (env:=env5) (i:=0) (show env5[0]?=some (boolVal (relationTest21 gx gy h)) from rfl))
  have run:=Eval.letE cx (Eval.letE cy (Eval.letE cg (Eval.letE ck (Eval.letE cr ef))))
  refine ⟨13+tx+P.length+1+(17+ty+P.length+1+(19+tg+P.length+1+
    (23+tk+P.length+1+(15+tr+P.length+1+tf+1)+1)+1)+1)+1,?_,?_⟩
  · simpa only [P,env0,env1,env2,env3,env4,env5,gx,gy,commonClassBody21,commonClassTest21] using run
  · unfold commonClassFee21
    dsimp only [P] at *
    omega

def commonHeadFee21 (P : Program) (n T : Nat) : Nat := commonClassFee21 P n T+P.length+60

theorem common_class_head_execution21 {n : Nat} (s : Flat19 n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (x y a : Fin n) (h : Palette) :
    BoundedRun classTargetsProgram21 [.nat a.val,classContext21 s x y h] commonClassHead21
      (boolVal (commonClassTest21 s x y h a))
      (commonHeadFee21 classTargetsProgram21 n s.tables.length) := by
  let P:=classTargetsProgram21
  let env:=[Value.nat a.val,classContext21 s x y h]
  obtain ⟨t,ev,paid⟩:=common_class_execution21 s bound x y a h
  have args:Evals P env [contextField 1,contextField 2,.var 0,contextField 3,contextField 0]
      [.nat x.val,.nat y.val,.nat a.val,tripleValue20 (tripleOf20 h),pairsVal s.tables] 25 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))) )
          (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil env)))))
  refine ⟨25+t+P.length+1,Eval.call args (show lookup P 11021=some commonClassBody21 from rfl) ev,?_⟩
  unfold commonHeadFee21
  dsimp only [P] at *
  omega

end SmallDiameterColoring.D3C65.Gain.Physical21
