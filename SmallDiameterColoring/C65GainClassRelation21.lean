import SmallDiameterColoring.C65GainClassTargetSource21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private def classPaletteWords21 (g : Palette) : PaletteWords19 :=
  ⟨[g 0,g 1,g 2],rfl,g,by intro a;fin_cases a <;> rfl⟩

private theorem class_palette_eval21 (P : Program) (g : Palette) (a : Color) :
    BoundedRun P [.nat 0,.nat 0,.nat a.val,tripleValue20 (tripleOf20 g)] paletteBody20
      (.nat (g a).val) (paletteTariff20 1) := by
  obtain ⟨t,ev,paid⟩:=palette_execution20 P (classPaletteWords21 g) (0:Fin 1) 0 a
  refine ⟨t,?_,paid⟩
  simpa only [palette_triple_source20,classPaletteWords21,ite_true] using ev

private theorem class_and_run21 {P : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun P env a (boolVal x) A) (hb : BoundedRun P env b (boolVal y) B) :
    BoundedRun P env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ea,pa⟩:=ha;obtain ⟨tb,eb,pb⟩:=hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=b) ea (Eval.lit env 0),by simp;omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=.lit 0) (by decide) ea eb,by simp;omega⟩

private theorem class_eq_run21 {P : Program} {env : List Value} {e f : Expr} {a b : Color} {A B : Nat}
    (ha : Eval P env e (.nat a.val) A) (hb : Eval P env f (.nat b.val) B) :
    BoundedRun P env (.bin .eq e f) (boolVal (decide (a=b))) (A+B+1001) := by
  have bound:=Arithmetic.scalarCost_bound .eq a.val b.val 3
    (by have:=a.isLt;omega) (by have:=b.isLt;omega)
    (by simp only [evalOp];split <;> omega)
  have ev:=Eval.bin .eq ha hb
  refine ⟨A+B+scalarCost .eq a.val b.val,?_,by norm_num at bound;omega⟩
  simpa only [evalOp,boolVal,decide_eq_true_eq,Fin.val_inj] using ev

def classRelationBody21 : Expr :=
  .letE (.call 9621 [.lit 0,.lit 0,.fst (.var 2),.var 1])
    (.letE (.call 9621 [.lit 0,.lit 0,.fst (.snd (.var 3)),.var 2])
      (.letE (.call 9621 [.lit 0,.lit 0,.snd (.snd (.var 4)),.var 3])
        (andExpr (andExpr (.bin .eq (.fst (.var 3)) (.var 2))
          (.bin .eq (.fst (.snd (.var 3))) (.var 1)))
          (.bin .eq (.snd (.snd (.var 3))) (.var 0)))))

def classRelationFee21 (P : Program) : Nat := 3*paletteTariff20 1+3*P.length+5000

theorem class_relation_execution21 (P : Program) (code : lookup P 9621=some paletteBody20)
    (gx gy h : Palette) :
    BoundedRun P [tripleValue20 (tripleOf20 gx),tripleValue20 (tripleOf20 gy),tripleValue20 (tripleOf20 h)]
      classRelationBody21 (boolVal (relationTest21 gx gy h)) (classRelationFee21 P) := by
  let env0:=[tripleValue20 (tripleOf20 gx),tripleValue20 (tripleOf20 gy),tripleValue20 (tripleOf20 h)]
  let env1:=Value.nat (gy (h 0)).val::env0
  let env2:=Value.nat (gy (h 1)).val::env1
  let env3:=Value.nat (gy (h 2)).val::env2
  obtain ⟨t0,e0,p0⟩:=class_palette_eval21 P gy (h 0)
  obtain ⟨t1,e1,p1⟩:=class_palette_eval21 P gy (h 1)
  obtain ⟨t2,e2,p2⟩:=class_palette_eval21 P gy (h 2)
  have args0:Evals P env0 [.lit 0,.lit 0,.fst (.var 2),.var 1]
      [.nat 0,.nat 0,.nat (h 0).val,tripleValue20 (tripleOf20 gy)] 13 := by
    simpa only [Nat.size_zero,tripleValue20,tripleOf20,moveVal,env0] using
      Evals.cons (Eval.lit env0 0) (Evals.cons (Eval.lit env0 0)
        (Evals.cons (Eval.fst (Eval.var (p:=P) (env:=env0) (i:=2) rfl))
          (Evals.cons (Eval.var (p:=P) (env:=env0) (i:=1) rfl) (Evals.nil env0))))
  have args1:Evals P env1 [.lit 0,.lit 0,.fst (.snd (.var 3)),.var 2]
      [.nat 0,.nat 0,.nat (h 1).val,tripleValue20 (tripleOf20 gy)] 16 := by
    simpa only [Nat.size_zero,tripleValue20,tripleOf20,moveVal,env1,env0] using
      Evals.cons (Eval.lit env1 0) (Evals.cons (Eval.lit env1 0)
        (Evals.cons (Eval.fst (Eval.snd (Eval.var (p:=P) (env:=env1) (i:=3) rfl)))
          (Evals.cons (Eval.var (p:=P) (env:=env1) (i:=2) rfl) (Evals.nil env1))))
  have args2:Evals P env2 [.lit 0,.lit 0,.snd (.snd (.var 4)),.var 3]
      [.nat 0,.nat 0,.nat (h 2).val,tripleValue20 (tripleOf20 gy)] 18 := by
    simpa only [Nat.size_zero,tripleValue20,tripleOf20,moveVal,env2,env1,env0] using
      Evals.cons (Eval.lit env2 0) (Evals.cons (Eval.lit env2 0)
        (Evals.cons (Eval.snd (Eval.snd (Eval.var (p:=P) (env:=env2) (i:=4) rfl)))
          (Evals.cons (Eval.var (p:=P) (env:=env2) (i:=3) rfl) (Evals.nil env2))))
  have c0:=Eval.call args0 code e0
  have c1:=Eval.call args1 code e1
  have c2:=Eval.call args2 code e2
  have g0:Eval P env3 (.fst (.var 3)) (.nat (gx 0).val) 5 := by
    simpa only [env3,env2,env1,env0,tripleValue20,tripleOf20,moveVal] using
      Eval.fst (Eval.var (p:=P) (env:=env3) (i:=3) rfl)
  have g1:Eval P env3 (.fst (.snd (.var 3))) (.nat (gx 1).val) 6 := by
    simpa only [env3,env2,env1,env0,tripleValue20,tripleOf20,moveVal] using
      Eval.fst (Eval.snd (Eval.var (p:=P) (env:=env3) (i:=3) rfl))
  have g2:Eval P env3 (.snd (.snd (.var 3))) (.nat (gx 2).val) 6 := by
    simpa only [env3,env2,env1,env0,tripleValue20,tripleOf20,moveVal] using
      Eval.snd (Eval.snd (Eval.var (p:=P) (env:=env3) (i:=3) rfl))
  obtain ⟨tr,rest,paid⟩:=class_and_run21
    (class_and_run21 (class_eq_run21 g0 (Eval.var (p:=P) (env:=env3) (i:=2) rfl))
      (class_eq_run21 g1 (Eval.var (p:=P) (env:=env3) (i:=1) rfl)))
    (class_eq_run21 g2 (Eval.var (p:=P) (env:=env3) (i:=0) rfl))
  have run:=Eval.letE c0 (Eval.letE c1 (Eval.letE c2 rest))
  refine ⟨13+t0+P.length+1+(16+t1+P.length+1+(18+t2+P.length+1+tr+1)+1)+1,?_,?_⟩
  · simpa only [env0,env1,env2,env3,classRelationBody21,relationTest21] using run
  · unfold classRelationFee21
    omega

end SmallDiameterColoring.D3C65.Gain.Physical21
