import SmallDiameterColoring.C65GainTargetSource21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def pathEitherBody21 : Expr := orExpr20
  (.call 11000 [.var 0,.var 1,.var 2,.var 3,.var 4])
  (.call 9322 [.var 0,.var 1,.var 2,.var 3,.var 4])
def pathTargetHead21 : Expr := .call 11001 [contextField 0,contextField 1,contextField 2,.var 0,contextField 4]
def pathTargetsFilter21 : Expr := filterLoopBody 11003 11002
def pathTargetsBody21 : Expr := .letE (.call 101 [.var 3])
  (.call 11003 [.var 0,exprList [.var 1,.var 2,.var 3,.lit 0,.var 4]])
def pathTargetsGainBody21 : Expr := .letE (.call 9606 [.var 0,.var 2])
  (.call 11004 [.var 0,.var 2,.var 4,.var 1])
def pathTargetsEntries21 : Program := [(11000,destBody15),(11001,pathEitherBody21),
  (11002,pathTargetHead21),(11003,pathTargetsFilter21),(11004,pathTargetsBody21),(11005,pathTargetsGainBody21)]
def pathTargetsProgram21 : Program := gainChooseProgram20++dest3Program20++pathTargetsEntries21

theorem path_targets_code21 : ServesCode20 pathTargetsProgram21 := by constructor <;> rfl

private theorem path_or21 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (orExpr20 a b) (boolVal (x||y)) (A+B+6) := by
  obtain ⟨ta,ha,hA⟩:=ha;obtain ⟨tb,hb,hB⟩:=hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=.lit 1) ha hb,by omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=b) (by decide) ha (Eval.lit env 1),by simp;omega⟩

def pathEitherTime21 (p : Program) (n L : Nat) : Nat := witnessTime15 p n+dest3Time20 p n L+2*p.length+100

theorem path_either_execution21 {n : Nat} (G : EGraph n) (s : State n)
    (hs:s.length≤3*n) (he:G.edges.length≤n*n) (v u : Fin n) :
    BoundedRun pathTargetsProgram21 [edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat n] pathEitherBody21
      (boolVal (decide (Dest G s v u ∨ Dest3 G s v u))) (pathEitherTime21 pathTargetsProgram21 n s.length) := by
  let p:=pathTargetsProgram21
  let env:=[edgesVal G,stateVal s,Value.nat v.val,.nat u.val,.nat n]
  have args:Evals p env [.var 0,.var 1,.var 2,.var 3,.var 4]
      [edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat n] 21 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env)))))
  obtain ⟨ta,ea,hA⟩:=dest_source_execution15 p rfl rfl rfl rfl rfl rfl rfl rfl rfl G s hs he v u
  rw [destC_value] at ea
  have first:BoundedRun p env (.call 11000 [.var 0,.var 1,.var 2,.var 3,.var 4])
      (boolVal (decide (Dest G s v u))) (witnessTime15 p n+p.length+22) :=
    ⟨_,Eval.call args (show lookup p 11000=some destBody15 from rfl) ea,by omega⟩
  obtain ⟨tb,eb,hB⟩:=dest3_execution20 p path_targets_code21 G s hs he v u
  have second:BoundedRun p env (.call 9322 [.var 0,.var 1,.var 2,.var 3,.var 4])
      (boolVal (decide (Dest3 G s v u))) (dest3Time20 p n s.length+p.length+22) :=
    ⟨_,Eval.call args (show lookup p 9322=some dest3Body20 from rfl) eb,by omega⟩
  obtain ⟨t,ev,paid⟩:=path_or21 first second
  refine ⟨t,?_,?_⟩
  · have value : (decide (Dest G s v u)||decide (Dest3 G s v u))=
        decide (Dest G s v u ∨ Dest3 G s v u) := by
      apply Bool.eq_iff_iff.mpr
      simp
    rw [value] at ev
    exact ev
  · unfold pathEitherTime21
    dsimp only [p] at paid
    omega

def pathFilterTime21 (p : Program) (n L k : Nat) : Nat :=
  loopFactor p (pathEitherTime21 p n L+p.length+34)*(5*k+1)

theorem path_target_head_execution21 {n : Nat} (G : EGraph n) (s : State n)
    (hs:s.length≤3*n) (he:G.edges.length≤n*n) (v u : Fin n) :
    BoundedRun pathTargetsProgram21 [.nat u.val,targetContext20 G s v 0] pathTargetHead21
      (boolVal (decide (Dest G s v u ∨ Dest3 G s v u)))
      (pathEitherTime21 pathTargetsProgram21 n s.length+pathTargetsProgram21.length+34) := by
  let p:=pathTargetsProgram21;let env:=[Value.nat u.val,targetContext20 G s v 0]
  obtain ⟨t,ev,paid⟩:=path_either_execution21 G s hs he v u
  have args:Evals p env [contextField 0,contextField 1,contextField 2,.var 0,contextField 4]
      [edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat n] 26 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Evals.nil env)))))
  exact ⟨_,Eval.call args (show lookup p 11001=some pathEitherBody21 from rfl) ev,by omega⟩

theorem path_filter_execution21 {n : Nat} (G : EGraph n) (s : State n)
    (hs:s.length≤3*n) (he:G.edges.length≤n*n) (v : Fin n) (targets : List (Fin n)) :
    BoundedRun pathTargetsProgram21 [natsVal (targets.map Fin.val),targetContext20 G s v 0] pathTargetsFilter21
      (natsVal ((targets.filter (fun u => decide (Dest G s v u ∨ Dest3 G s v u))).map Fin.val))
      (pathFilterTime21 pathTargetsProgram21 n s.length targets.length) := by
  let p:=pathTargetsProgram21
  let f:=fun u : Fin n => (decide (Dest G s v u ∨ Dest3 G s v u),1)
  obtain ⟨t,ev,paid⟩:=filter_loop_execution p 11003 11002 pathTargetHead21 rfl rfl
    (fun u : Fin n => Value.nat u.val) f targets (targetContext20 G s v 0)
    (pathEitherTime21 p n s.length+p.length+34)
    (fun u _ => by simpa only [f,Nat.mul_one] using path_target_head_execution21 G s hs he v u)
  have count:=Costed.filterM_bound f targets 1 (by intro u hu;rfl)
  refine ⟨t,?_,?_⟩
  · simpa only [pathTargetsFilter21,Costed.filterM_value,f,natsVal,List.map_map,Function.comp_def] using ev
  · exact paid.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f targets).2≤5*targets.length+1))

end SmallDiameterColoring.D3C65.Gain.Physical21
