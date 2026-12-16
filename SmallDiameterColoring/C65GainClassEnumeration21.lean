import SmallDiameterColoring.C65GainCommonClassRAM21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def commonFilterFee21 (P : Program) (n T k : Nat) : Nat :=
  loopFactor P (commonHeadFee21 P n T)*(5*k+1)

theorem common_class_filter_execution21 {n : Nat} (s : Flat19 n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (x y : Fin n) (h : Palette) (xs : List (Fin n)) :
    BoundedRun classTargetsProgram21 [natsVal (xs.map Fin.val),classContext21 s x y h] commonClassFilter21
      (natsVal ((xs.filter (commonClassTest21 s x y h)).map Fin.val))
      (commonFilterFee21 classTargetsProgram21 n s.tables.length xs.length) := by
  let P:=classTargetsProgram21
  let f:=fun a : Fin n => (commonClassTest21 s x y h a,1)
  obtain ⟨t,ev,paid⟩:=filter_loop_execution P 11023 11022 commonClassHead21 rfl rfl
    (fun a : Fin n=>Value.nat a.val) f xs (classContext21 s x y h) (commonHeadFee21 P n s.tables.length)
    (fun a _=>by simpa only [f,Nat.mul_one] using common_class_head_execution21 s bound x y a h)
  have count:=Costed.filterM_bound f xs 1 (by intro a ha;rfl)
  refine ⟨t,?_,paid.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f xs).2≤5*xs.length+1))⟩
  simpa only [commonClassFilter21,Costed.filterM_value,f,natsVal,List.map_map,Function.comp_def] using ev

def commonEnumerationFee21 (P : Program) (n T : Nat) : Nat :=
  Arithmetic.rangeTime P n+commonFilterFee21 P n T n+2*P.length+100

theorem common_class_enumeration_execution21 {n : Nat} (s : Flat19 n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (x y : Fin n) (h : Palette) :
    BoundedRun classTargetsProgram21 [.nat n,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]
      commonClassEnumeration21 (natsVal ((commonClassList21 s x y h).map Fin.val))
      (commonEnumerationFee21 classTargetsProgram21 n s.tables.length) := by
  let P:=classTargetsProgram21
  let env:=[Value.nat n,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]
  let vs:=List.finRange n
  let env1:=natsVal (vs.map Fin.val)::env
  have range:=Arithmetic.range_body_execution P rfl rfl n
  have rc:Eval P env (.call 101 [.var 0]) (natsVal (vs.map Fin.val))
      (3+Arithmetic.rangeTime P n+P.length+1) := by
    simpa only [vs,←List.map_coe_finRange n,List.map_map,Function.comp_def,natsVal] using
      Eval.call (Evals.cons (Eval.var (p:=P) (env:=env) (i:=0) rfl) (Evals.nil env))
        (show lookup P 101=some Arithmetic.rangeBody from rfl) range
  obtain ⟨tf,ef,paid⟩:=common_class_filter_execution21 s bound x y h vs
  have args:Evals P env1 [.var 0,exprList [.var 2,.var 3,.var 4,.var 5]]
      [natsVal (vs.map Fin.val),classContext21 s x y h] 27 :=
    Evals.cons (Eval.var rfl) (Evals.cons
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
        (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env1))))) (Evals.nil env1))
  have fc:=Eval.call args (show lookup P 11023=some commonClassFilter21 from rfl) ef
  refine ⟨(3+Arithmetic.rangeTime P n+P.length+1)+(27+tf+P.length+1)+1,?_,?_⟩
  · simpa only [commonClassEnumeration21,commonClassList21,vs,env,env1] using Eval.letE rc fc
  · simp only [vs,List.length_finRange] at paid
    unfold commonEnumerationFee21
    dsimp only [P] at *
    omega

def classAdjHeadFee21 (P : Program) (n T : Nat) : Nat := classAdjFee21 P n T+P.length+20
def classAdjFilterFee21 (P : Program) (n T k : Nat) : Nat := loopFactor P (classAdjHeadFee21 P n T)*(5*k+1)

theorem class_adj_head_execution21 {n : Nat} (s : Flat19 n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (a w : Fin n) :
    BoundedRun classTargetsProgram21 [.nat a.val,targetAdjContext21 s w] targetAdjHead21
      (boolVal (strongAdjacency20 s a w)) (classAdjHeadFee21 classTargetsProgram21 n s.tables.length) := by
  let P:=classTargetsProgram21;let env:=[Value.nat a.val,targetAdjContext21 s w]
  obtain ⟨t,ev,paid⟩:=class_adj_execution21 s bound a w
  have args:Evals P env [.var 0,contextField 1,contextField 0]
      [.nat a.val,.nat w.val,pairsVal s.tables] 12 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil env)))
  refine ⟨12+t+P.length+1,Eval.call args (show lookup P 9603=some adjacencyBody20 from rfl) ev,?_⟩
  unfold classAdjHeadFee21
  dsimp only [P] at *
  omega

theorem class_adj_filter_execution21 {n : Nat} (s : Flat19 n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (w : Fin n) (xs : List (Fin n)) :
    BoundedRun classTargetsProgram21 [natsVal (xs.map Fin.val),targetAdjContext21 s w] targetAdjFilter21
      (natsVal ((xs.filter (fun a=>strongAdjacency20 s a w)).map Fin.val))
      (classAdjFilterFee21 classTargetsProgram21 n s.tables.length xs.length) := by
  let P:=classTargetsProgram21
  let f:=fun a : Fin n => (strongAdjacency20 s a w,1)
  obtain ⟨t,ev,paid⟩:=filter_loop_execution P 11026 11025 targetAdjHead21 rfl rfl
    (fun a : Fin n=>Value.nat a.val) f xs (targetAdjContext21 s w) (classAdjHeadFee21 P n s.tables.length)
    (fun a _=>by simpa only [f,Nat.mul_one] using class_adj_head_execution21 s bound a w)
  have count:=Costed.filterM_bound f xs 1 (by intro a ha;rfl)
  refine ⟨t,?_,paid.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f xs).2≤5*xs.length+1))⟩
  simpa only [targetAdjFilter21,Costed.filterM_value,f,natsVal,List.map_map,Function.comp_def] using ev

end SmallDiameterColoring.D3C65.Gain.Physical21
