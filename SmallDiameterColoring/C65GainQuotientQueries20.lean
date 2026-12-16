import SmallDiameterColoring.C65GainQuotientPalette20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19 Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

-- Environments are physical words and lists; no callback is an instruction.
-- unary: [x,y,u,a,palette,domains,i]
def quotientUnaryBody20 : Expr := .letE (.call 9620 [.var 0,.var 1,.var 6])
  (.letE (.call 9621 [.var 2,.var 7,.var 4,.var 5])
    (.letE (.call 0 [.pair (.var 8) (.var 0),.var 7])
      (.ite (.bin .eq (.var 2) (.var 5)) (.var 0) (.lit 1))))

-- mappedCell: [y,a,b,palette,tables,i,j]
def mappedCellBody20 : Expr := .letE (.call 9621 [.var 0,.var 5,.var 1,.var 3])
  (.letE (.call 9621 [.var 1,.var 7,.var 3,.var 4])
    (.call 9610 [.var 6,.pair (.pair (.var 7) (.var 1)) (.pair (.var 8) (.var 0))]))

def quotientQueryExtra20 : Program :=
  [(9620,ownerBody19),(9621,paletteBody20),(9622,quotientUnaryBody20),(9623,mappedCellBody20)]
def quotientQueryProgram20 : Program := gainFinalProgram20++quotientQueryExtra20

def unaryFee20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (u : Fin k) (a : Color) (i : Fin (k+1)) : Nat :=
  ownerTariff19 x.val y.val i.val+paletteTariff20 (k+1)+
    memFactor quotientQueryProgram20 (3*(k+1)+3)*(s.domains.length+1)+
    scalarCost .eq (ownerNat19 x.val y.val i.val) u.val+3*quotientQueryProgram20.length+200

theorem quotient_unary_execution20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (p : PaletteWords19) (u : Fin k) (a : Color) (i : Fin (k+1)) :
    BoundedRun quotientQueryProgram20
      [.nat x.val,.nat y.val,.nat u.val,.nat a.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,.nat i.val]
      quotientUnaryBody20 (boolVal (quotientUnaryC19 s x y p u a i).1) (unaryFee20 s x y u a i) := by
  let code:=quotientQueryProgram20
  let owner:=ownerNat19 x.val y.val i.val
  let color:=(if i=y then p.spec a else a)
  let hit:=(domQueryC19 s i color).1
  let env0:=[Value.nat x.val,.nat y.val,.nat u.val,.nat a.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,.nat i.val]
  let env1:=Value.nat owner::env0
  let env2:=Value.nat color.val::env1
  let env3:=boolVal hit::env2
  obtain ⟨ownerTicks,owned,oCost⟩:=owner_execution19 code x.val y.val i.val
  have ownerArgs : Evals code env0 [.var 0,.var 1,.var 6] [.nat x.val,.nat y.val,.nat i.val] 14 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have callOwner:=Eval.call ownerArgs (show lookup code 9620=some ownerBody19 from rfl) owned
  obtain ⟨tc,colored,cCost⟩:=palette_execution20 code p y i a
  have colorArgs : Evals code env1 [.var 2,.var 7,.var 4,.var 5]
      [.nat y.val,.nat i.val,.nat a.val,tripleValue20 (paletteTriple20 p)] 27 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))
  have callColor:=Eval.call colorArgs (show lookup code 9621=some paletteBody20 from rfl) colored
  have hi:=i.isLt;have hc:=color.isLt
  obtain ⟨tq,queried,qCost⟩:=memPair_body_execution code (show lookup code 0=some memPairBody from rfl)
    (indexPair (i,color)) (s.domains.map indexPair) (3*(k+1)+3)
    (by dsimp only [indexPair];omega) (by
      intro item member
      obtain ⟨⟨j,b⟩,_,rfl⟩:=List.mem_map.mp member
      have hj:=j.isLt;have hb:=b.isLt
      dsimp only [indexPair];omega)
  rw [memC_indexPair] at queried qCost
  have queryArgs : Evals code env2 [.pair (.var 8) (.var 0),.var 7]
      [pairVal (indexPair (i,color)),stateVal s.domains] 22 :=
    Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have callQuery:=Eval.call queryArgs (show lookup code 0=some memPairBody from rfl) queried
  have final : ∃t,Eval code env3 (.ite (.bin .eq (.var 2) (.var 5)) (.var 0) (.lit 1))
      (boolVal (decide (owner≠u.val)||hit)) t ∧ t≤scalarCost .eq owner u.val+20 := by
    have test : Eval code env3 (.bin .eq (.var 2) (.var 5)) (.nat (evalOp .eq owner u.val))
        (3+6+scalarCost .eq owner u.val) := Eval.bin .eq (Eval.var rfl) (Eval.var rfl)
    by_cases equal : owner=u.val
    · refine ⟨(3+6+scalarCost .eq owner u.val)+1+1+1,?_,by omega⟩
      have cond : Eval code env3 (.bin .eq (.var 2) (.var 5)) (.nat 1)
          (3+6+scalarCost .eq owner u.val) := by simpa only [evalOp,if_pos equal] using test
      simpa only [equal,ne_eq,not_true_eq_false,decide_false,Bool.false_or,Nat.size_one] using
        Eval.ite_pos (no:=.lit 1) (by decide : (1:Nat)≠0) cond (Eval.var (p:=code) (env:=env3) (i:=0) rfl)
    · refine ⟨(3+6+scalarCost .eq owner u.val)+2+1,?_,by omega⟩
      have cond : Eval code env3 (.bin .eq (.var 2) (.var 5)) (.nat 0)
          (3+6+scalarCost .eq owner u.val) := by simpa only [evalOp,if_neg equal] using test
      simpa only [equal,ne_eq,not_false_eq_true,decide_true,Bool.true_or,boolVal,Nat.size_one] using
        Eval.ite_zero (yes:=.var 0) cond (Eval.lit env3 1)
  obtain ⟨tf,final,fCost⟩:=final
  have paletteSource : (paletteQueryC19 p y i a).1=color := by
    rw [paletteQuery_source19]
    simp only [Phase18.mergePalettes18,color]
    split <;> rfl
  have value : (quotientUnaryC19 s x y p u a i).1=(decide (owner≠u.val)||hit) := by
    simp only [quotientUnaryC19,paletteSource,ownerQueryC19,owner,hit]
  have sourceBound:=(memC_bound (i,color) s.domains)
  have paid:=qCost.trans (Nat.mul_le_mul_left (memFactor code (3*(k+1)+3)) sourceBound)
  refine ⟨(14+ownerTicks+code.length+1)+((27+tc+code.length+1)+((22+tq+code.length+1)+tf+1)+1)+1,?_,?_⟩
  · rw [value]
    exact Eval.letE callOwner (Eval.letE callColor (Eval.letE callQuery final))
  · unfold unaryFee20
    dsimp only [code,owner] at *
    omega

end SmallDiameterColoring.D3C65.Gain.Physical20
