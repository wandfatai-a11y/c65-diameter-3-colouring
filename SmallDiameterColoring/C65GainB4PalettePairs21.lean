import SmallDiameterColoring.C65GainB4Programs21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Solver18 Control21 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open GeometryRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def colorPairsLiteralTime21 : List (Color×Color)→Nat
  | []=>1
  | st::xs=>st.1.val.size+st.2.val.size+3+colorPairsLiteralTime21 xs+1

private theorem color_pairs_literal21 (P : Program) (env : List Value) (xs : List (Color×Color)) :
    Eval P env (colorPairsExpr21 xs) (listVal (xs.map colorPairValue21)) (colorPairsLiteralTime21 xs) := by
  induction xs with
  | nil => exact Eval.nil _
  | cons st xs ih =>
      convert Eval.pair (Eval.pair (Eval.lit env st.1.val) (Eval.lit env st.2.val)) ih using 1 <;>
        simp only [colorPairsExpr21,colorPairsLiteralTime21,colorPairValue21,pairVal,exprList,
          listVal,List.map_cons,List.foldr_cons,List.foldr_nil] <;> omega

private theorem color_pairs_literal_cost21 (xs : List (Color×Color)) :
    colorPairsLiteralTime21 xs≤8*xs.length+1 := by
  have small (c : Color) : c.val.size≤2 := Nat.size_le.mpr (by have:=c.isLt;norm_num;omega)
  induction xs with
  | nil => simp [colorPairsLiteralTime21]
  | cons st xs ih =>
      have a:=small st.1;have b:=small st.2
      simp only [colorPairsLiteralTime21,List.length_cons]
      omega

def unequalPairHeadFee21 (P : Program) : Nat := paletteTariff20 1+P.length+1100

theorem unequal_pair_head_execution21 (h : Palette) (st : Color×Color) :
    BoundedRun b4Program21 [colorPairValue21 st,tripleValue20 (tripleOf20 h)] unequalPairHead21
      (boolVal (decide (st.2≠h st.1))) (unequalPairHeadFee21 b4Program21) := by
  let P:=b4Program21
  let env0:=[colorPairValue21 st,tripleValue20 (tripleOf20 h)]
  let env1:=Value.nat (h st.1).val::env0
  obtain ⟨tp,ep,pp⟩:=palette_execution20 P (paletteWords21 h) (0:Fin 1) 0 st.1
  have palette:Eval P [.nat 0,.nat 0,.nat st.1.val,tripleValue20 (tripleOf20 h)] paletteBody20
      (.nat (h st.1).val) tp := by
    simpa only [palette_triple_source20,paletteWords21,ite_true] using ep
  have args:Evals P env0 [.lit 0,.lit 0,.fst (.var 0),.var 1]
      [.nat 0,.nat 0,.nat st.1.val,tripleValue20 (tripleOf20 h)] 11 := by
    simpa only [Nat.size_zero] using Evals.cons (Eval.lit env0 0) (Evals.cons (Eval.lit env0 0)
      (Evals.cons (Eval.fst (Eval.var (p:=P) (env:=env0) (i:=0) rfl))
        (Evals.cons (Eval.var (p:=P) (env:=env0) (i:=1) rfl) (Evals.nil env0))))
  have called:=Eval.call args (show lookup P 9621=some paletteBody20 from rfl) palette
  have scalar:=Arithmetic.scalarCost_bound .eq st.2.val (h st.1).val 3
    (by have:=st.2.isLt;omega) (by have:=(h st.1).isLt;omega) (by simp only [evalOp];split <;> omega)
  have eq:BoundedRun P env1 (.bin .eq (.snd (.var 1)) (.var 0)) (boolVal (decide (st.2=h st.1))) 1005 := by
    refine ⟨4+scalarCost .eq st.2.val (h st.1).val,?_,by norm_num at scalar;omega⟩
    simpa only [evalOp,boolVal,decide_eq_true_eq,Fin.val_inj] using
      Eval.bin .eq (Eval.snd (Eval.var (p:=P) (env:=env1) (i:=1) rfl))
        (Eval.var (p:=P) (env:=env1) (i:=0) rfl)
  obtain ⟨tr,er,pr⟩:=negate_eval20 eq
  have neg:Bool.not (decide (st.2=h st.1))=decide (st.2≠h st.1) := by simp
  rw [neg] at er
  refine ⟨11+tp+P.length+1+tr+1,?_,?_⟩
  · simpa only [unequalPairHead21,env0,env1] using Eval.letE called er
  · unfold unequalPairHeadFee21
    dsimp only [P] at *
    omega

theorem unequal_pairs_filter_execution21 (h : Palette) (xs : List (Color×Color)) :
    BoundedRun b4Program21 [listVal (xs.map colorPairValue21),tripleValue20 (tripleOf20 h)] unequalPairFilter21
      (listVal ((xs.filter (fun st=>decide (st.2≠h st.1))).map colorPairValue21))
      (loopFactor b4Program21 (unequalPairHeadFee21 b4Program21)*(5*xs.length+1)) := by
  let f:=fun st : Color×Color=>(decide (st.2≠h st.1),1)
  obtain ⟨t,ev,paid⟩:=filter_loop_execution b4Program21 15002 15001 unequalPairHead21 rfl rfl
    colorPairValue21 f xs (tripleValue20 (tripleOf20 h)) (unequalPairHeadFee21 b4Program21)
    (fun st _=>by simpa only [f,Nat.mul_one] using unequal_pair_head_execution21 h st)
  have count:=Costed.filterM_bound f xs 1 (by intro st hst;rfl)
  refine ⟨t,?_,paid.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f xs).2≤5*xs.length+1))⟩
  simpa only [unequalPairFilter21,Costed.filterM_value,f] using ev

def unequalPairsFee21 (P : Program) : Nat := loopFactor P (unequalPairHeadFee21 P)*46+P.length+100

theorem unequal_pairs_execution21 (h : Palette) :
    BoundedRun b4Program21 [tripleValue20 (tripleOf20 h)] unequalPairsBody21
      (listVal ((unequalColorPairs18 h).map colorPairValue21)) (unequalPairsFee21 b4Program21) := by
  let P:=b4Program21;let env:=[tripleValue20 (tripleOf20 h)]
  have literal:=color_pairs_literal21 P env allColorPairs21
  have args:Evals P env [colorPairsExpr21 allColorPairs21,.var 0]
      [listVal (allColorPairs21.map colorPairValue21),tripleValue20 (tripleOf20 h)] (colorPairsLiteralTime21 allColorPairs21+4) :=
    Evals.cons literal (Evals.cons (Eval.var rfl) (Evals.nil env))
  obtain ⟨t,ev,paid⟩:=unequal_pairs_filter_execution21 h allColorPairs21
  have cost:=color_pairs_literal_cost21 allColorPairs21
  have size:allColorPairs21.length=9 := by decide
  rw [size] at cost paid
  refine ⟨colorPairsLiteralTime21 allColorPairs21+4+t+P.length+1,?_,?_⟩
  · simpa only [unequalPairsBody21,unequal_pairs_filter_source21] using
      Eval.call args (show lookup P 15002=some unequalPairFilter21 from rfl) ev
  · unfold unequalPairsFee21
    dsimp only [P] at *
    omega

end SmallDiameterColoring.D3C65.Gain.Physical21
