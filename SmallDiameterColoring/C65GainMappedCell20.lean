import SmallDiameterColoring.C65GainQuotientQueries20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19 Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem quotient_query_preserves_cell20 : PreservesLookup20 gainTerminalProgram20 quotientQueryProgram20 := by
  intro label body found
  exact append_preserves_lookup20 gainFinalProgram20 quotientQueryExtra20 label body
    (append_preserves_lookup20 gainTerminalProgram20 gainFinalExtra20 label body found)

def mappedCellFee20 {n : Nat} (s : Flat19 n) : Nat :=
  2*paletteTariff20 n+(quotientQueryProgram20.length+1)*cellFee20 n*(s.tables.length+1)+
    3*quotientQueryProgram20.length+100

theorem mapped_cell_execution20 {k : Nat} (s : Flat19 (k+1)) (p : PaletteWords19)
    (bound : ∀x∈s.tables,x.1≤3*(k+1)+3 ∧ x.2≤3*(k+1)+3)
    (y i j : Fin (k+1)) (a b : Color) :
    BoundedRun quotientQueryProgram20
      [.nat y.val,.nat a.val,.nat b.val,tripleValue20 (paletteTriple20 p),pairsVal s.tables,.nat i.val,.nat j.val]
      mappedCellBody20
      (boolVal (physicalCellC19 s i j (paletteQueryC19 p y i a).1 (paletteQueryC19 p y j b).1).1)
      (mappedCellFee20 s) := by
  let code:=quotientQueryProgram20
  let ca:=if i=y then p.spec a else a
  let cb:=if j=y then p.spec b else b
  let env0:=[Value.nat y.val,.nat a.val,.nat b.val,tripleValue20 (paletteTriple20 p),pairsVal s.tables,.nat i.val,.nat j.val]
  let env1:=Value.nat ca.val::env0
  let env2:=Value.nat cb.val::env1
  obtain ⟨ta,first,aCost⟩:=palette_execution20 code p y i a
  obtain ⟨tb,second,bCost⟩:=palette_execution20 code p y j b
  have firstArgs : Evals code env0 [.var 0,.var 5,.var 1,.var 3]
      [.nat y.val,.nat i.val,.nat a.val,tripleValue20 (paletteTriple20 p)] 18 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))
  have firstCall:=Eval.call firstArgs (show lookup code 9621=some paletteBody20 from rfl) first
  have secondArgs : Evals code env1 [.var 1,.var 7,.var 3,.var 4]
      [.nat y.val,.nat j.val,.nat b.val,tripleValue20 (paletteTriple20 p)] 24 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))
  have secondCall:=Eval.call secondArgs (show lookup code 9621=some paletteBody20 from rfl) second
  obtain ⟨tc,cell,cCost⟩:=cell_execution20 s bound (i,ca,j,cb)
  obtain ⟨tu,lifted,uCost⟩:=eval_transport20 quotient_query_preserves_cell20 cell
  have cellArgs : Evals code env2
      [.var 6,.pair (.pair (.var 7) (.var 1)) (.pair (.var 8) (.var 0))]
      [pairsVal s.tables,quadVal19 (i,ca,j,cb)] 33 :=
    Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.pair (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Eval.pair (Eval.var rfl) (Eval.var rfl))) (Evals.nil _))
  have cellCall:=Eval.call cellArgs (show lookup code 9610=some tableCellBody20 from rfl) lifted
  have ai : (paletteQueryC19 p y i a).1=ca := by
    rw [paletteQuery_source19];simp only [Phase18.mergePalettes18,ca];split <;> rfl
  have bj : (paletteQueryC19 p y j b).1=cb := by
    rw [paletteQuery_source19];simp only [Phase18.mergePalettes18,cb];split <;> rfl
  refine ⟨(18+ta+code.length+1)+((24+tb+code.length+1)+(33+tu+code.length+1)+1)+1,?_,?_⟩
  · rw [ai,bj]
    exact Eval.letE firstCall (Eval.letE secondCall cellCall)
  · have paid:=uCost.trans (Nat.mul_le_mul_left (quotientQueryProgram20.length+1) cCost)
    rw [←Nat.mul_assoc] at paid
    unfold mappedCellFee20
    dsimp only [code] at *
    omega

end SmallDiameterColoring.D3C65.Gain.Physical20
