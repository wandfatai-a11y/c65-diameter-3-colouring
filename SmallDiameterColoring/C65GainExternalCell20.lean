import SmallDiameterColoring.C65GainMappedCell20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19 Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

-- [x,y,u,a,v,b,palette,tables,i,j]
def externalCellBody20 : Expr := .letE (.call 9620 [.var 0,.var 1,.var 8])
  (.letE (.call 9620 [.var 1,.var 2,.var 10])
    (.letE (.call 9623 [.var 3,.var 5,.var 7,.var 8,.var 9,.var 10,.var 11])
      (.ite (.bin .eq (.var 2) (.var 5))
        (.ite (.bin .eq (.var 1) (.var 7)) (.ite (.var 0) (.lit 0) (.lit 1)) (.lit 1)) (.lit 1))))

def externalExtra20 : Program := [(9624,externalCellBody20)]
def externalProgram20 : Program := quotientQueryProgram20++externalExtra20

def externalCellFee20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (u v : Fin k) (i j : Fin (k+1)) : Nat :=
  ownerTariff19 x.val y.val i.val+ownerTariff19 x.val y.val j.val+
    (externalProgram20.length+1)*mappedCellFee20 s+
    scalarCost .eq (ownerNat19 x.val y.val i.val) u.val+
    scalarCost .eq (ownerNat19 x.val y.val j.val) v.val+3*externalProgram20.length+300

private theorem external_final20 (code : Program) (tail : List Value) (frameX frameY frameA : Value)
    (oi oj u v : Nat) (hit : Bool) :
    ∃t,Eval code (boolVal hit::Value.nat oj::.nat oi::frameX::frameY::.nat u::frameA::.nat v::tail)
      (.ite (.bin .eq (.var 2) (.var 5))
        (.ite (.bin .eq (.var 1) (.var 7)) (.ite (.var 0) (.lit 0) (.lit 1)) (.lit 1)) (.lit 1))
      (boolVal (!(decide (oi=u)&&decide (oj=v)&&hit))) t ∧
      t≤scalarCost .eq oi u+scalarCost .eq oj v+50 := by
  let env:=boolVal hit::Value.nat oj::.nat oi::frameX::frameY::.nat u::frameA::.nat v::tail
  have first : Eval code env (.bin .eq (.var 2) (.var 5)) (.nat (evalOp .eq oi u))
      (3+6+scalarCost .eq oi u) := Eval.bin .eq (Eval.var rfl) (Eval.var rfl)
  have second : Eval code env (.bin .eq (.var 1) (.var 7)) (.nat (evalOp .eq oj v))
      (2+8+scalarCost .eq oj v) := Eval.bin .eq (Eval.var rfl) (Eval.var rfl)
  by_cases hi : oi=u
  · have fi : Eval code env (.bin .eq (.var 2) (.var 5)) (.nat 1)
        (3+6+scalarCost .eq oi u) := by simpa only [evalOp,if_pos hi] using first
    by_cases hj : oj=v
    · have sj : Eval code env (.bin .eq (.var 1) (.var 7)) (.nat 1)
          (2+8+scalarCost .eq oj v) := by simpa only [evalOp,if_pos hj] using second
      cases hit with
      | false =>
        have test : Eval code env (.var 0) (.nat 0) 1 := by
          simpa only [env,boolVal] using Eval.var (p:=code) (env:=env) (i:=0) rfl
        have inner:=Eval.ite_zero (yes:=.lit 0) test (Eval.lit env 1)
        have mid:=Eval.ite_pos (no:=.lit 1) (by decide : (1:Nat)≠0) sj inner
        refine ⟨(3+6+scalarCost .eq oi u)+((2+8+scalarCost .eq oj v)+(1+2+1)+1+1)+1+1,?_,by omega⟩
        simpa only [env,hi,hj,ite_true,ite_false,decide_true,Bool.true_and,Bool.and_false,Bool.not_false,boolVal,Nat.size_one] using
          Eval.ite_pos (no:=.lit 1) (by decide : (1:Nat)≠0) fi mid
      | true =>
        have test : Eval code env (.var 0) (.nat 1) 1 := by
          simpa only [env,boolVal] using Eval.var (p:=code) (env:=env) (i:=0) rfl
        have inner:=Eval.ite_pos (no:=.lit 1) (by decide : (1:Nat)≠0) test (Eval.lit env 0)
        have mid:=Eval.ite_pos (no:=.lit 1) (by decide : (1:Nat)≠0) sj inner
        refine ⟨(3+6+scalarCost .eq oi u)+((2+8+scalarCost .eq oj v)+(1+1+1+1)+1+1)+1+1,?_,by omega⟩
        simpa only [env,hi,hj,ite_true,ite_false,decide_true,Bool.true_and,Bool.not_true,boolVal,Nat.size_one,Nat.size_zero] using
          Eval.ite_pos (no:=.lit 1) (by decide : (1:Nat)≠0) fi mid
    · have sj : Eval code env (.bin .eq (.var 1) (.var 7)) (.nat 0)
          (2+8+scalarCost .eq oj v) := by simpa only [evalOp,if_neg hj] using second
      have mid:=Eval.ite_zero (yes:=.ite (.var 0) (.lit 0) (.lit 1)) sj (Eval.lit env 1)
      refine ⟨(3+6+scalarCost .eq oi u)+((2+8+scalarCost .eq oj v)+2+1)+1+1,?_,by omega⟩
      simpa only [env,hi,hj,ite_true,ite_false,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.not_false,boolVal,Nat.size_one] using
        Eval.ite_pos (no:=.lit 1) (by decide : (1:Nat)≠0) fi mid
  · have fi : Eval code env (.bin .eq (.var 2) (.var 5)) (.nat 0)
        (3+6+scalarCost .eq oi u) := by simpa only [evalOp,if_neg hi] using first
    refine ⟨(3+6+scalarCost .eq oi u)+2+1,?_,by omega⟩
    simpa only [env,hi,ite_true,ite_false,decide_false,Bool.false_and,Bool.not_false,boolVal,Nat.size_one] using
      Eval.ite_zero (yes:=.ite (.bin .eq (.var 1) (.var 7)) (.ite (.var 0) (.lit 0) (.lit 1)) (.lit 1)) fi (Eval.lit env 1)

theorem external_cell_execution20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19)
    (bound : ∀z∈s.tables,z.1≤3*(k+1)+3 ∧ z.2≤3*(k+1)+3)
    (m : ClosureMove k) (i j : Fin (k+1)) :
    BoundedRun externalProgram20 [.nat x.val,.nat y.val,.nat m.1.val,.nat m.2.1.val,
      .nat m.2.2.1.val,.nat m.2.2.2.val,tripleValue20 (paletteTriple20 p),pairsVal s.tables,.nat i.val,.nat j.val]
      externalCellBody20 (boolVal (quotientExternalC19 s x y p m (i,j)).1)
      (externalCellFee20 s x y m.1 m.2.2.1 i j) := by
  let code:=externalProgram20
  let oi:=ownerNat19 x.val y.val i.val
  let oj:=ownerNat19 x.val y.val j.val
  let hit:=(physicalCellC19 s i j (paletteQueryC19 p y i m.2.1).1 (paletteQueryC19 p y j m.2.2.2).1).1
  let env0:=[Value.nat x.val,.nat y.val,.nat m.1.val,.nat m.2.1.val,.nat m.2.2.1.val,.nat m.2.2.2.val,
    tripleValue20 (paletteTriple20 p),pairsVal s.tables,.nat i.val,.nat j.val]
  let env1:=Value.nat oi::env0
  let env2:=Value.nat oj::env1
  let env3:=boolVal hit::env2
  obtain ⟨ti,first,iCost⟩:=owner_execution19 code x.val y.val i.val
  obtain ⟨tj,second,jCost⟩:=owner_execution19 code x.val y.val j.val
  have ia : Evals code env0 [.var 0,.var 1,.var 8] [.nat x.val,.nat y.val,.nat i.val] 16 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have ic:=Eval.call ia (show lookup code 9620=some ownerBody19 from rfl) first
  have ja : Evals code env1 [.var 1,.var 2,.var 10] [.nat x.val,.nat y.val,.nat j.val] 20 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have jc:=Eval.call ja (show lookup code 9620=some ownerBody19 from rfl) second
  obtain ⟨tm,mapped,mCost⟩:=mapped_cell_execution20 s p bound y i j m.2.1 m.2.2.2
  obtain ⟨tu,lifted,uCost⟩:=eval_append20 externalExtra20 mapped
  have ma : Evals code env2 [.var 3,.var 5,.var 7,.var 8,.var 9,.var 10,.var 11]
      [.nat y.val,.nat m.2.1.val,.nat m.2.2.2.val,tripleValue20 (paletteTriple20 p),pairsVal s.tables,.nat i.val,.nat j.val] 68 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))))
  have mc:=Eval.call ma (show lookup code 9623=some mappedCellBody20 from rfl) lifted
  -- Preserve all nonqueried environment cells: the final test may only inspect
  -- the two computed owners, the target pair and the physical query result.
  have final : ∃t,Eval code env3
      (.ite (.bin .eq (.var 2) (.var 5))
        (.ite (.bin .eq (.var 1) (.var 7)) (.ite (.var 0) (.lit 0) (.lit 1)) (.lit 1)) (.lit 1))
      (boolVal (!(decide (oi=m.1.val)&&decide (oj=m.2.2.1.val)&&hit))) t ∧
      t≤scalarCost .eq oi m.1.val+scalarCost .eq oj m.2.2.1.val+50 := by
    -- These value words replace the two irrelevant placeholders of the helper.
    -- Reprove the same fixed test with the actual frame by expression congruence.
    have generic:=external_final20 code [Value.nat m.2.2.2.val,tripleValue20 (paletteTriple20 p),pairsVal s.tables,.nat i.val,.nat j.val]
      (.nat x.val) (.nat y.val) (.nat m.2.1.val) oi oj m.1.val m.2.2.1.val hit
    exact generic
  obtain ⟨tf,final,fCost⟩:=final
  refine ⟨(16+ti+code.length+1)+((20+tj+code.length+1)+((68+tu+code.length+1)+tf+1)+1)+1,?_,?_⟩
  · have source : (quotientExternalC19 s x y p m (i,j)).1=
        !(decide (oi=m.1.val)&&decide (oj=m.2.2.1.val)&&hit) := rfl
    rw [source]
    exact Eval.letE ic (Eval.letE jc (Eval.letE mc final))
  · have paid:=uCost.trans (Nat.mul_le_mul_left (externalProgram20.length+1) mCost)
    unfold externalCellFee20
    dsimp only [code,oi,oj] at *
    omega

end SmallDiameterColoring.D3C65.Gain.Physical20
