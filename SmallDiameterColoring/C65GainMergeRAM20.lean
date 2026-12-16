import SmallDiameterColoring.C65GainDomainsBound20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def flatValue20 {n : Nat} (s : Flat19 n) : Value := .pair (stateVal s.domains) (pairsVal s.tables)

-- [new k,x,y,palette,old domains,old tables]
def quotientBody20 : Expr := .letE (.call 9640 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5])
  (.letE (.call 9633 [.var 1,.var 2,.var 3,.var 4,.var 6]) (.pair (.var 1) (.var 0)))
def mergeBody20 : Expr := .letE (.call 9641 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5])
  (.letE (.call 9008 [.var 1,.snd (.var 0),.fst (.var 0)]) (.pair (.var 0) (.snd (.var 1))))
def mergeExtra20 : Program := [(9641,quotientBody20),(9642,mergeBody20)]
def mergeProgram20 : Program := quotientDomainsProgram20++mergeExtra20

theorem merge_preserves_tables20 : PreservesLookup20 quotientTablesProgram20 mergeProgram20 := by
  intro label body found
  exact append_preserves_lookup20 quotientDomainsProgram20 mergeExtra20 label body
    (append_preserves_lookup20 atomsProgram20 quotientDomainsExtra20 label body
      (append_preserves_lookup20 quotientDomainProgram20 atomsExtra20 label body
        (append_preserves_lookup20 unaryScanProgram20 quotientDomainExtra20 label body
          (append_preserves_lookup20 quotientTablesProgram20 unaryScanExtra20 label body found))))

theorem merge_preserves_closure20 : PreservesLookup20 completeClosureProgram19 mergeProgram20 := by
  intro label body found
  exact merge_preserves_tables20 label body
    (append_preserves_lookup20 quotientCellProgram20 quotientTablesExtra20 label body
      (quotient_cell_preserves_generator20 label body found))

def quotientPhysicalFee20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19) : Nat :=
  (mergeProgram20.length+1)*(quotientDomainsFee20 s x y p+quotientTablesFee20 s x y p)+2*mergeProgram20.length+100

theorem quotient_physical_execution20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1))
    (bound : ∀z∈s.tables,z.1≤3*(k+1)+3 ∧ z.2≤3*(k+1)+3) :
    BoundedRun mergeProgram20 [.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,pairsVal s.tables]
      quotientBody20 (flatValue20 (quotientC19 s x y ne p).1) (quotientPhysicalFee20 s x y p) := by
  let code:=mergeProgram20
  let env0:=[Value.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,pairsVal s.tables]
  let env1:=stateVal (quotientDomainsC19 s x y p).1::env0
  let env2:=pairsVal (quotientTablesC19 s x y p).1::env1
  obtain ⟨td,domains,dCost⟩:=quotient_domains_execution20 s x y p hl ht bound
  obtain ⟨tdu,domainsRun,duCost⟩:=eval_append20 mergeExtra20 domains
  have dArgs : Evals code env0 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5]
      [.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,pairsVal s.tables] 28 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))))
  have dCall:=Eval.call dArgs (show lookup code 9640=some quotientDomainsBody20 from rfl) domainsRun
  obtain ⟨tt,tables,tCost⟩:=quotient_tables_execution20 s x y p ht bound
  obtain ⟨ttu,tablesRun,tuCost⟩:=eval_transport20 merge_preserves_tables20 tables
  have tArgs : Evals code env1 [.var 1,.var 2,.var 3,.var 4,.var 6]
      [.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),pairsVal s.tables] 27 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
  have tCall:=Eval.call tArgs (show lookup code 9633=some quotientTablesBody20 from rfl) tablesRun
  have returned : Eval code env2 (.pair (.var 1) (.var 0)) (flatValue20 (quotientC19 s x y ne p).1) 4 :=
    Eval.pair (Eval.var rfl) (Eval.var rfl)
  have paidD:=duCost.trans (Nat.mul_le_mul_left (code.length+1) dCost)
  have paidT:=tuCost.trans (Nat.mul_le_mul_left (code.length+1) tCost)
  have paidSum:=Nat.add_le_add paidD paidT
  rw [←Nat.mul_add] at paidSum
  refine ⟨(28+tdu+code.length+1)+((27+ttu+code.length+1)+4+1)+1,
    Eval.letE dCall (Eval.letE tCall returned),?_⟩
  unfold quotientPhysicalFee20
  dsimp only [code] at *
  omega

def mergePhysicalFee20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19) : Nat :=
  quotientPhysicalFee20 s x y p+(mergeProgram20.length+1)*1000000000000*(k+3)^8+2*mergeProgram20.length+100

theorem merge_physical_execution20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1))
    (bound : ∀z∈s.tables,z.1≤3*(k+1)+3 ∧ z.2≤3*(k+1)+3) :
    BoundedRun mergeProgram20 [.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,pairsVal s.tables]
      mergeBody20 (flatValue20 (mergeC19 s x y ne p).1) (mergePhysicalFee20 s x y p) := by
  let code:=mergeProgram20
  let raw:=(quotientC19 s x y ne p).1
  let env0:=[Value.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,pairsVal s.tables]
  let env1:=flatValue20 raw::env0
  let env2:=stateVal (closeC19 raw).1.domains::env1
  obtain ⟨tq,quotient,qCost⟩:=quotient_physical_execution20 s x y ne p hl ht bound
  have qArgs : Evals code env0 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5]
      [.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,pairsVal s.tables] 28 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))))
  have qCall:=Eval.call qArgs (show lookup code 9641=some quotientBody20 from rfl) quotient
  have shape:=quotient_shape19 s x y ne p
  obtain ⟨tc,closed,cCost⟩:=complete_closure_RAM19 raw shape.2.2 shape.1 shape.2.1
  obtain ⟨tu,lifted,uCost⟩:=eval_transport20 merge_preserves_closure20 closed
  have cArgs : Evals code env1 [.var 1,.snd (.var 0),.fst (.var 0)]
      [.nat k,pairsVal raw.tables,stateVal raw.domains] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _)))
  have cCall:=Eval.call cArgs (show lookup code 9008=some completeCloseBody19 from rfl) lifted
  have returned : Eval code env2 (.pair (.var 0) (.snd (.var 1))) (flatValue20 (mergeC19 s x y ne p).1) 5 := by
    change Eval code env2 (.pair (.var 0) (.snd (.var 1)))
      (.pair (stateVal (closeC19 raw).1.domains) (pairsVal (closeC19 raw).1.tables)) 5
    rw [close_tables19]
    exact Eval.pair (Eval.var rfl) (Eval.snd (Eval.var rfl))
  have paid:=uCost.trans (Nat.mul_le_mul_left (code.length+1) cCost)
  rw [←Nat.mul_assoc] at paid
  refine ⟨(28+tq+code.length+1)+((10+tu+code.length+1)+5+1)+1,
    Eval.letE qCall (Eval.letE cCall returned),?_⟩
  unfold mergePhysicalFee20
  dsimp only [code] at *
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
