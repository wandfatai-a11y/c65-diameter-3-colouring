import SmallDiameterColoring.C65GainExternalScan20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19 Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem external_all_source20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19)
    (m : ClosureMove k) :
    (Costed.allM (fun z => quotientExternalC19 s x y p m (z.1,z.2.2.1)) (closureMoves (k+1))).1=
      (Costed.allM (quotientExternalC19 s x y p m) ((List.finRange (k+1)).product (List.finRange (k+1)))).1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [Costed.allM_value,List.all_eq_true]
  constructor
  · intro h ij member
    exact h (ij.1,0,ij.2,0) (closureMoves_complete _)
  · intro h z member
    exact h (z.1,z.2.2.1) (by simp)

-- [old n,x,y,u,a,v,b,palette,tables]
def quotientCellBody20 : Expr := .letE (.call 9007 [.var 0])
  (.letE (.call 9627 [.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.var 0])
    (.ite (.bin .eq (.var 5) (.var 7)) (.lit 0) (.ite (.var 0) (.lit 0) (.lit 1))))

def quotientCellExtra20 : Program := [(9628,quotientCellBody20)]
def quotientCellProgram20 : Program := externalScanProgram20++quotientCellExtra20

theorem quotient_cell_preserves_generator20 : PreservesLookup20 completeClosureProgram19 quotientCellProgram20 := by
  intro label body found
  exact append_preserves_lookup20 externalScanProgram20 quotientCellExtra20 label body
    (append_preserves_lookup20 externalProgram20 externalScanExtra20 label body
      (append_preserves_lookup20 quotientQueryProgram20 externalExtra20 label body
        (append_preserves_lookup20 gainFinalProgram20 quotientQueryExtra20 label body
          (append_preserves_lookup20 gainTerminalProgram20 gainFinalExtra20 label body
            (terminal_catalog_preserves_generator20 label body found)))))

def quotientCellFee20 {n : Nat} (s : Flat19 n) : Nat :=
  (quotientCellProgram20.length+1)*100000*(n+3)^5+
    (quotientCellProgram20.length+1)*((9*n*n+1)*externalScanUnit20 s)+
    1+(3*(n+4)+1)^3+2*quotientCellProgram20.length+200

theorem quotient_cell_execution20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19)
    (bound : ∀z∈s.tables,z.1≤3*(k+1)+3 ∧ z.2≤3*(k+1)+3) (m : ClosureMove k) :
    BoundedRun quotientCellProgram20 [.nat (k+1),.nat x.val,.nat y.val,.nat m.1.val,.nat m.2.1.val,
      .nat m.2.2.1.val,.nat m.2.2.2.val,tripleValue20 (paletteTriple20 p),pairsVal s.tables]
      quotientCellBody20 (boolVal (quotientForbiddenC19 s x y p m).1) (quotientCellFee20 s) := by
  let code:=quotientCellProgram20
  let all:=(Costed.allM (quotientExternalC19 s x y p m)
    ((List.finRange (k+1)).product (List.finRange (k+1)))).1
  let env0:=[Value.nat (k+1),.nat x.val,.nat y.val,.nat m.1.val,.nat m.2.1.val,
    .nat m.2.2.1.val,.nat m.2.2.2.val,tripleValue20 (paletteTriple20 p),pairsVal s.tables]
  let env1:=quadListVal19 (closureMoves (k+1))::env0
  let env2:=boolVal all::env1
  obtain ⟨tg,generator,gCost⟩:=eval_transport20 quotient_cell_preserves_generator20 (candidates_execution19 (k+1))
  have generatorBound:=gCost.trans (Nat.mul_le_mul_left (quotientCellProgram20.length+1) (candidates_polynomial19 (k+1)))
  have genArgs : Evals code env0 [.var 0] [.nat (k+1)] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have genCall:=Eval.call genArgs (show lookup code 9007=some candidatesBody19 from rfl) generator
  obtain ⟨ta,scan,aCost⟩:=external_all_execution20 s x y p bound m (closureMoves (k+1))
  rw [external_all_source20] at scan
  obtain ⟨tu,scanned,uCost⟩:=eval_append20 quotientCellExtra20 scan
  have scanArgs : Evals code env1 [.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.var 0]
      [.nat x.val,.nat y.val,.nat m.1.val,.nat m.2.1.val,.nat m.2.2.1.val,.nat m.2.2.2.val,
        tripleValue20 (paletteTriple20 p),pairsVal s.tables,quadListVal19 (closureMoves (k+1))] 63 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.nil _)))))))))
  have scanCall:=Eval.call scanArgs (show lookup code 9627=some externalAllBody20 from rfl) scanned
  have final : ∃t,Eval code env2
      (.ite (.bin .eq (.var 5) (.var 7)) (.lit 0) (.ite (.var 0) (.lit 0) (.lit 1)))
      (boolVal (decide (m.1≠m.2.2.1)&& !all)) t ∧ t≤scalarCost .eq m.1.val m.2.2.1.val+30 := by
    have test : Eval code env2 (.bin .eq (.var 5) (.var 7)) (.nat (evalOp .eq m.1.val m.2.2.1.val))
        (6+8+scalarCost .eq m.1.val m.2.2.1.val) := Eval.bin .eq (Eval.var rfl) (Eval.var rfl)
    by_cases eq : m.1=m.2.2.1
    · have values:=congrArg Fin.val eq
      have cond : Eval code env2 (.bin .eq (.var 5) (.var 7)) (.nat 1)
          (6+8+scalarCost .eq m.1.val m.2.2.1.val) := by simpa only [evalOp,values,ite_true] using test
      refine ⟨(6+8+scalarCost .eq m.1.val m.2.2.1.val)+1+1+1,?_,by omega⟩
      simpa only [eq,ne_eq,not_true_eq_false,decide_false,Bool.false_and,boolVal,ite_false,Nat.size_zero,Nat.size_one] using
        Eval.ite_pos (no:=.ite (.var 0) (.lit 0) (.lit 1)) (by decide : (1:Nat)≠0) cond (Eval.lit env2 0)
    · have values : m.1.val≠m.2.2.1.val:=fun h => eq (Fin.ext h)
      have cond : Eval code env2 (.bin .eq (.var 5) (.var 7)) (.nat 0)
          (6+8+scalarCost .eq m.1.val m.2.2.1.val) := by simpa only [evalOp,if_neg values] using test
      cases result:all with
      | false =>
        have inner : Eval code env2 (.ite (.var 0) (.lit 0) (.lit 1)) (.nat 1) (1+2+1) := by
          have t : Eval code env2 (.var 0) (.nat 0) 1 := by simpa only [env2,result,boolVal,ite_false] using Eval.var (p:=code) (env:=env2) (i:=0) rfl
          simpa only [Nat.size_one] using Eval.ite_zero (yes:=.lit 0) t (Eval.lit env2 1)
        refine ⟨(6+8+scalarCost .eq m.1.val m.2.2.1.val)+(1+2+1)+1,?_,by omega⟩
        simpa only [eq,ne_eq,not_false_eq_true,decide_true,Bool.true_and,result,Bool.not_false,boolVal,ite_true] using
          Eval.ite_zero (yes:=.lit 0) cond inner
      | true =>
        have inner : Eval code env2 (.ite (.var 0) (.lit 0) (.lit 1)) (.nat 0) (1+1+1+1) := by
          have t : Eval code env2 (.var 0) (.nat 1) 1 := by simpa only [env2,result,boolVal,ite_true] using Eval.var (p:=code) (env:=env2) (i:=0) rfl
          simpa only [Nat.size_zero,Nat.size_one] using Eval.ite_pos (no:=.lit 1) (by decide : (1:Nat)≠0) t (Eval.lit env2 0)
        refine ⟨(6+8+scalarCost .eq m.1.val m.2.2.1.val)+(1+1+1+1)+1,?_,by omega⟩
        simpa only [eq,ne_eq,not_false_eq_true,decide_true,Bool.true_and,result,Bool.not_true,boolVal,ite_false] using
          Eval.ite_zero (yes:=.lit 0) cond inner
  obtain ⟨tf,final,fCost⟩:=final
  have hu:=m.1.isLt;have hv:=m.2.2.1.isLt
  have eqBound:=Arithmetic.scalarCost_bound .eq m.1.val m.2.2.1.val (k+1+4) (by omega) (by omega)
    (by simp only [evalOp];split <;> omega)
  refine ⟨(3+tg+code.length+1)+((63+tu+code.length+1)+tf+1)+1,?_,?_⟩
  · exact Eval.letE genCall (Eval.letE scanCall final)
  · have paid:=uCost.trans (Nat.mul_le_mul_left (quotientCellProgram20.length+1) aCost)
    rw [closureMoves_length] at paid
    rw [←Nat.mul_assoc] at generatorBound
    unfold quotientCellFee20
    dsimp only [code] at *
    omega

end SmallDiameterColoring.D3C65.Gain.Physical20
