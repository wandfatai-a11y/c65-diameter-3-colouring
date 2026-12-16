import SmallDiameterColoring.C65GainClassEnumeration21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem filtered_nonempty21 (f : α→Bool) (xs : List α) :
    Bool.not ((xs.filter f).isEmpty)=xs.any f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h:f x <;> simp [List.filter_cons,h,ih]

private theorem target_and_run21 {P : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : Eval P env a (boolVal x) A) (hb : BoundedRun P env b (boolVal y) B) :
    BoundedRun P env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨tb,eb,pb⟩:=hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=b) ha (Eval.lit env 0),by simp <;> omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=.lit 0) (by decide) ha eb,by simp <;> omega⟩

def classTargetHeadFee21 (P : Program) (n T k : Nat) : Nat :=
  ternaryTime15 P n+classAdjFilterFee21 P n T k+2*P.length+100

theorem class_target_head_execution21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (w : Fin n) (xs : List (Fin n)) :
    BoundedRun classTargetsProgram21 [.nat w.val,classTargetContext21 s xs] classTargetHead21
      (boolVal (decide (Ternary s.domains w) && xs.any (fun a=>strongAdjacency20 s a w)))
      (classTargetHeadFee21 classTargetsProgram21 n s.tables.length xs.length) := by
  let P:=classTargetsProgram21
  let f:=fun a=>strongAdjacency20 s a w
  let hits:=xs.filter f
  let flag:=decide (Ternary s.domains w)
  let env0:=[Value.nat w.val,classTargetContext21 s xs]
  let env1:=boolVal flag::env0
  let env2:=natsVal (hits.map Fin.val)::env1
  obtain ⟨tt,et,pt⟩:=ternary_body_execution15 P rfl rfl s.domains hl w
  rw [ternaryC_result] at et
  have ta:Evals P env0 [contextField 0,.var 0] [stateVal s.domains,.nat w.val] 7 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil env0))
  have tc:=Eval.call ta (show lookup P 20=some ternaryBody15 from rfl) et
  obtain ⟨tf,ef,pf⟩:=class_adj_filter_execution21 s bound w xs
  have fa:Evals P env1 [.fst (.snd (.snd (.var 2))),exprList [.fst (.snd (.var 2)),.var 1]]
      [natsVal (xs.map Fin.val),targetAdjContext21 s w] 19 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
      (Evals.cons (Eval.pair (Eval.fst (Eval.snd (Eval.var rfl)))
        (Eval.pair (Eval.var rfl) (Eval.nil env1))) (Evals.nil env1))
  have fc:=Eval.call fa (show lookup P 11026=some targetAdjFilter21 from rfl) ef
  have neRun:BoundedRun P env2 (.ite (.isnil (.var 0)) (.lit 0) (.lit 1))
      (boolVal (xs.any f)) 5 := by
    have source:=filtered_nonempty21 f xs
    cases eq:hits with
    | nil =>
      have value:xs.any f=false := by
        have empty:xs.filter f=[]:=eq
        simpa only [empty,List.isEmpty_nil,Bool.not_true] using source.symm
      have test:Eval P env2 (.isnil (.var 0)) (.nat 1) 2 := by
        simpa only [env2,eq,natsVal,List.map_nil,listVal] using
          Eval.isnil_nil (Eval.var (p:=P) (env:=[Value.nil]++env1) (i:=0) rfl)
      refine ⟨5,?_,le_rfl⟩
      simpa only [value,boolVal,Bool.false_eq_true,Nat.size_zero,ite_false,Nat.size_one] using
        Eval.ite_pos (no:=.lit 1) (by decide : (1:Nat)≠0) test (Eval.lit env2 0)
    | cons a as =>
      have value:xs.any f=true := by
        have nonempty:xs.filter f=a::as:=eq
        simpa only [nonempty,List.isEmpty_cons,Bool.not_false] using source.symm
      have test:Eval P env2 (.isnil (.var 0)) (.nat 0) 2 := by
        simpa only [env2,eq,natsVal,List.map_cons,listVal] using
          Eval.isnil_pair (Eval.var (p:=P) (env:=[Value.pair (.nat a.val) (natsVal (as.map Fin.val))]++env1) (i:=0) rfl)
      refine ⟨5,?_,le_rfl⟩
      simpa only [value,boolVal,Nat.size_one,ite_true] using
        Eval.ite_zero (yes:=.lit 0) test (Eval.lit env2 1)
  have flagRun:Eval P env2 (.var 1) (boolVal flag) 2 := Eval.var rfl
  obtain ⟨tr,er,pr⟩:=target_and_run21 flagRun neRun
  have run:=Eval.letE tc (Eval.letE fc er)
  refine ⟨(7+tt+P.length+1)+((19+tf+P.length+1)+tr+1)+1,?_,?_⟩
  · simpa only [classTargetHead21,env0,env1,env2,flag,hits,f] using run
  · unfold classTargetHeadFee21
    dsimp only [P] at *
    omega

def classTargetsFilterFee21 (P : Program) (n T m k : Nat) : Nat :=
  loopFactor P (classTargetHeadFee21 P n T m)*(5*k+1)

theorem class_targets_filter_execution21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (xs ws : List (Fin n)) :
    BoundedRun classTargetsProgram21 [natsVal (ws.map Fin.val),classTargetContext21 s xs] classTargetsFilter21
      (natsVal ((ws.filter (fun w=>decide (Ternary s.domains w) && xs.any (fun a=>strongAdjacency20 s a w))).map Fin.val))
      (classTargetsFilterFee21 classTargetsProgram21 n s.tables.length xs.length ws.length) := by
  let P:=classTargetsProgram21
  let f:=fun w : Fin n => (decide (Ternary s.domains w) && xs.any (fun a=>strongAdjacency20 s a w),1)
  obtain ⟨t,ev,paid⟩:=filter_loop_execution P 11028 11027 classTargetHead21 rfl rfl
    (fun w : Fin n=>Value.nat w.val) f ws (classTargetContext21 s xs) (classTargetHeadFee21 P n s.tables.length xs.length)
    (fun w _=>by simpa only [f,Nat.mul_one] using class_target_head_execution21 s hl bound w xs)
  have count:=Costed.filterM_bound f ws 1 (by intro w hw;rfl)
  refine ⟨t,?_,paid.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f ws).2≤5*ws.length+1))⟩
  simpa only [classTargetsFilter21,Costed.filterM_value,f,natsVal,List.map_map,Function.comp_def] using ev

def classTargetsFee21 {n : Nat} (s : Flat19 n) : Nat :=
  commonEnumerationFee21 classTargetsProgram21 n s.tables.length+Arithmetic.rangeTime classTargetsProgram21 n+
    classTargetsFilterFee21 classTargetsProgram21 n s.tables.length n n+3*classTargetsProgram21.length+200

theorem class_targets_execution21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (x y : Fin n) (h : Palette) :
    BoundedRun classTargetsProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]
      classTargetsBody21 (natsVal ((classTargetsList21 s x y h).map Fin.val)) (classTargetsFee21 s) := by
  let P:=classTargetsProgram21
  let xs:=commonClassList21 s x y h
  let vs:=List.finRange n
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]
  let env1:=natsVal (xs.map Fin.val)::env0
  let env2:=natsVal (vs.map Fin.val)::env1
  obtain ⟨tc,ec,pc⟩:=common_class_enumeration_execution21 s bound x y h
  have ca:Evals P env0 [.var 0,.var 2,.var 3,.var 4,.var 5]
      [.nat n,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)] 25 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env0)))))
  have cc:=Eval.call ca (show lookup P 11024=some commonClassEnumeration21 from rfl) ec
  have range:=Arithmetic.range_body_execution P rfl rfl n
  have rc:Eval P env1 (.call 101 [.var 1]) (natsVal (vs.map Fin.val))
      (4+Arithmetic.rangeTime P n+P.length+1) := by
    simpa only [vs,←List.map_coe_finRange n,List.map_map,Function.comp_def,natsVal] using
      Eval.call (Evals.cons (Eval.var (p:=P) (env:=env1) (i:=1) rfl) (Evals.nil env1))
        (show lookup P 101=some Arithmetic.rangeBody from rfl) range
  obtain ⟨tf,ef,pf⟩:=class_targets_filter_execution21 s hl bound xs vs
  have fa:Evals P env2 [.var 0,exprList [.var 3,.var 4,.var 1]]
      [natsVal (vs.map Fin.val),classTargetContext21 s xs] 19 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env2)))) (Evals.nil env2))
  have fc:=Eval.call fa (show lookup P 11028=some classTargetsFilter21 from rfl) ef
  refine ⟨(25+tc+P.length+1)+((4+Arithmetic.rangeTime P n+P.length+1)+(19+tf+P.length+1)+1)+1,?_,?_⟩
  · simpa only [classTargetsBody21,classTargetsList21,classTargetTest21,env0,env1,env2,xs,vs] using Eval.letE cc (Eval.letE rc fc)
  · have size:xs.length≤n := (List.length_filter_le _ _).trans (by simp)
    have mono:classTargetsFilterFee21 P n s.tables.length xs.length vs.length≤
        classTargetsFilterFee21 P n s.tables.length n n := by
      simp only [vs,List.length_finRange]
      unfold classTargetsFilterFee21 classTargetHeadFee21 classAdjFilterFee21 loopFactor
      gcongr
    have paid:=pf.trans mono
    unfold classTargetsFee21
    dsimp only [P] at *
    omega

end SmallDiameterColoring.D3C65.Gain.Physical21
