import SmallDiameterColoring.C65GainUnaryScan20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19 Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- [old n,x,y,u,a,palette,domains,tables]
def quotientDomainBody20 : Expr := .letE (.call 101 [.var 0])
  (.letE (.call 9007 [.var 1])
    (.letE (.call 9634 [.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 1])
      (.ite (.var 0) (.call 9627 [.var 4,.var 5,.var 6,.var 7,.var 6,.var 7,.var 8,.var 10,.var 1]) (.lit 0))))

def quotientDomainExtra20 : Program := [(9635,quotientDomainBody20)]
def quotientDomainProgram20 : Program := unaryScanProgram20++quotientDomainExtra20

theorem domain_preserves_scan20 : PreservesLookup20 externalScanProgram20 quotientDomainProgram20 := by
  intro label body found
  exact append_preserves_lookup20 unaryScanProgram20 quotientDomainExtra20 label body
    (append_preserves_lookup20 quotientTablesProgram20 unaryScanExtra20 label body
      (append_preserves_lookup20 quotientCellProgram20 quotientTablesExtra20 label body
        (append_preserves_lookup20 externalScanProgram20 quotientCellExtra20 label body found)))

theorem domain_preserves_generator20 : PreservesLookup20 completeClosureProgram19 quotientDomainProgram20 := by
  intro label body found
  exact append_preserves_lookup20 unaryScanProgram20 quotientDomainExtra20 label body
    (append_preserves_lookup20 quotientTablesProgram20 unaryScanExtra20 label body
      (append_preserves_lookup20 quotientCellProgram20 quotientTablesExtra20 label body
        (quotient_cell_preserves_generator20 label body found)))

def quotientDomainCellFee20 {n : Nat} (s : Flat19 n) : Nat :=
  Arithmetic.rangeTime quotientDomainProgram20 n+
    (quotientDomainProgram20.length+1)*100000*(n+3)^5+
    (quotientDomainProgram20.length+1)*((n+1)*unaryScanUnit20 n)+
    (quotientDomainProgram20.length+1)*((9*n*n+1)*externalScanUnit20 s)+
    4*quotientDomainProgram20.length+300

theorem quotient_domain_cell_execution20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19)
    (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1))
    (bound : ∀z∈s.tables,z.1≤3*(k+1)+3 ∧ z.2≤3*(k+1)+3) (u : Fin k) (a : Color) :
    BoundedRun quotientDomainProgram20 [.nat (k+1),.nat x.val,.nat y.val,.nat u.val,.nat a.val,
      tripleValue20 (paletteTriple20 p),stateVal s.domains,pairsVal s.tables]
      quotientDomainBody20 (boolVal (quotientDomainC19 s x y p (u,a)).1) (quotientDomainCellFee20 s) := by
  let code:=quotientDomainProgram20
  let unary:=(Costed.allM (quotientUnaryC19 s x y p u a) (List.finRange (k+1))).1
  let internal:=(Costed.allM (quotientInternalC19 s x y p u a)
    ((List.finRange (k+1)).product (List.finRange (k+1)))).1
  let env0:=[Value.nat (k+1),.nat x.val,.nat y.val,.nat u.val,.nat a.val,
    tripleValue20 (paletteTriple20 p),stateVal s.domains,pairsVal s.tables]
  let env1:=natsVal (List.range (k+1))::env0
  let env2:=quadListVal19 (closureMoves (k+1))::env1
  let env3:=boolVal unary::env2
  have range:=Arithmetic.range_body_execution code (show lookup code 100=some Arithmetic.appendBody from rfl)
    (show lookup code 101=some Arithmetic.rangeBody from rfl) (k+1)
  have rangeArgs : Evals code env0 [.var 0] [.nat (k+1)] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have rangeCall:=Eval.call rangeArgs (show lookup code 101=some Arithmetic.rangeBody from rfl) range
  obtain ⟨tg,generated,gCost⟩:=eval_transport20 domain_preserves_generator20 (candidates_execution19 (k+1))
  have gBound:=gCost.trans (Nat.mul_le_mul_left (quotientDomainProgram20.length+1) (candidates_polynomial19 (k+1)))
  rw [←Nat.mul_assoc] at gBound
  have genArgs : Evals code env1 [.var 1] [.nat (k+1)] 4 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have genCall:=Eval.call genArgs (show lookup code 9007=some candidatesBody19 from rfl) generated
  obtain ⟨ta,allUnary,aCost⟩:=unary_all_execution20 s x y p hl ht u a (List.finRange (k+1))
  rw [List.map_coe_finRange] at allUnary
  obtain ⟨tu,unaryRun,uCost⟩:=eval_append20 quotientDomainExtra20 allUnary
  have unaryArgs : Evals code env2 [.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 1]
      [.nat x.val,.nat y.val,.nat u.val,.nat a.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,natsVal (List.range (k+1))] 49 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))))
  have unaryCall:=Eval.call unaryArgs (show lookup code 9634=some unaryAllBody20 from rfl) unaryRun
  have unaryPaid:=uCost.trans (Nat.mul_le_mul_left (quotientDomainProgram20.length+1) aCost)
  simp only [List.length_finRange] at unaryPaid
  have final : ∃t,Eval code env3
      (.ite (.var 0) (.call 9627 [.var 4,.var 5,.var 6,.var 7,.var 6,.var 7,.var 8,.var 10,.var 1]) (.lit 0))
      (boolVal (unary&&internal)) t ∧
      t≤(quotientDomainProgram20.length+1)*((9*(k+1)*(k+1)+1)*externalScanUnit20 s)+code.length+100 := by
    cases res:unary with
    | false =>
      have test : Eval code env3 (.var 0) (.nat 0) 1 := by
        simpa only [env3,res,boolVal,ite_false] using Eval.var (p:=code) (env:=env3) (i:=0) rfl
      refine ⟨1+1+1,?_,by omega⟩
      simpa only [res,Bool.false_and,boolVal,ite_false,Nat.size_zero] using
        Eval.ite_zero (yes:=.call 9627 [.var 4,.var 5,.var 6,.var 7,.var 6,.var 7,.var 8,.var 10,.var 1]) test (Eval.lit env3 0)
    | true =>
      obtain ⟨ti,allInternal,iCost⟩:=external_all_execution20 s x y p bound (u,a,u,a) (closureMoves (k+1))
      rw [external_all_source20] at allInternal
      have same : quotientExternalC19 s x y p (u,a,u,a)=quotientInternalC19 s x y p u a := rfl
      rw [same] at allInternal
      obtain ⟨tv,lifted,vCost⟩:=eval_transport20 domain_preserves_scan20 allInternal
      have args : Evals code env3 [.var 4,.var 5,.var 6,.var 7,.var 6,.var 7,.var 8,.var 10,.var 1]
          [.nat x.val,.nat y.val,.nat u.val,.nat a.val,.nat u.val,.nat a.val,
            tripleValue20 (paletteTriple20 p),pairsVal s.tables,quadListVal19 (closureMoves (k+1))] 73 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
            (Evals.cons (Eval.var rfl) (Evals.nil _)))))))))
      have called:=Eval.call args (show lookup code 9627=some externalAllBody20 from rfl) lifted
      have test : Eval code env3 (.var 0) (.nat 1) 1 := by
        simpa only [env3,res,boolVal,ite_true] using Eval.var (p:=code) (env:=env3) (i:=0) rfl
      refine ⟨1+(73+tv+code.length+1)+1+1,?_,?_⟩
      · simpa only [res,Bool.true_and,Nat.size_one] using Eval.ite_pos (no:=.lit 0) (by decide : (1:Nat)≠0) test called
      · have paid:=vCost.trans (Nat.mul_le_mul_left (quotientDomainProgram20.length+1) iCost)
        rw [closureMoves_length] at paid
        omega
  obtain ⟨tf,final,fCost⟩:=final
  refine ⟨(3+Arithmetic.rangeTime code (k+1)+code.length+1)+
    ((4+tg+code.length+1)+((49+tu+code.length+1)+tf+1)+1)+1,?_,?_⟩
  · exact Eval.letE rangeCall (Eval.letE genCall (Eval.letE unaryCall final))
  · unfold quotientDomainCellFee20
    dsimp only [code] at *
    omega

end SmallDiameterColoring.D3C65.Gain.Physical20
