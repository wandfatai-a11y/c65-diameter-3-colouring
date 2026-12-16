import SmallDiameterColoring.C65GainQuotientFees20
import SmallDiameterColoring.CandidateLoops15

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 Physical19 Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def quotientContext20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19) : Value :=
  .pair (.nat (k+1)) (.pair (.nat x.val) (.pair (.nat y.val)
    (.pair (tripleValue20 (paletteTriple20 p)) (pairsVal s.tables))))

def quotientCellAdapterBody20 : Expr := .call 9628
  [.fst (.var 1),.fst (.snd (.var 1)),.fst (.snd (.snd (.var 1))),
   .fst (.fst (.var 0)),.snd (.fst (.var 0)),.fst (.snd (.var 0)),.snd (.snd (.var 0)),
   .fst (.snd (.snd (.snd (.var 1)))),.snd (.snd (.snd (.snd (.var 1))))]

def quotientKeyBody20 : Expr :=
  .pair (keyExpr19 (.fst (.fst (.var 0))) (.snd (.fst (.var 0))))
    (keyExpr19 (.fst (.snd (.var 0))) (.snd (.snd (.var 0))))

-- [k,x,y,palette,tables]. The old cardinality k+1 is computed, not supplied
-- by a hidden callback. Both the full candidate list and encoded cells are built.
def quotientTablesBody20 : Expr := .letE (.call 9007 [.var 0])
  (.letE (.call 9630 [.var 0,
    .pair (.bin .add (.var 1) (.lit 1)) (.pair (.var 2) (.pair (.var 3) (.pair (.var 4) (.var 5))))])
    (.call 9632 [.var 0,.nil]))

def quotientTablesExtra20 : Program :=
  [(9629,quotientCellAdapterBody20),(9630,filterLoopBody 9630 9629),
   (9631,quotientKeyBody20),(9632,mapLoopBody 9632 9631),(9633,quotientTablesBody20)]
def quotientTablesProgram20 : Program := quotientCellProgram20++quotientTablesExtra20

def quotientAdapterFactor20 (n : Nat) : Nat :=
  (quotientTablesProgram20.length+1)*100000000000000000000*(n+10)^10+
    quotientTablesProgram20.length+100

theorem quotient_adapter_execution20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19)
    (ht : s.tables.length≤9*(k+1)*(k+1))
    (bound : ∀z∈s.tables,z.1≤3*(k+1)+3 ∧ z.2≤3*(k+1)+3) (m : ClosureMove k) :
    BoundedRun quotientTablesProgram20 [quadVal19 m,quotientContext20 s x y p] quotientCellAdapterBody20
      (boolVal (quotientForbiddenC19 s x y p m).1)
      (quotientAdapterFactor20 (k+1)*(quotientForbiddenC19 s x y p m).2) := by
  let code:=quotientTablesProgram20
  let env:=[quadVal19 m,quotientContext20 s x y p]
  obtain ⟨tc,cell,cCost⟩:=quotient_cell_execution20 s x y p bound m
  obtain ⟨tu,lifted,uCost⟩:=eval_append20 quotientTablesExtra20 cell
  have args : Evals code env
      [.fst (.var 1),.fst (.snd (.var 1)),.fst (.snd (.snd (.var 1))),
       .fst (.fst (.var 0)),.snd (.fst (.var 0)),.fst (.snd (.var 0)),.snd (.snd (.var 0)),
       .fst (.snd (.snd (.snd (.var 1)))),.snd (.snd (.snd (.snd (.var 1))))]
      [.nat (k+1),.nat x.val,.nat y.val,.nat m.1.val,.nat m.2.1.val,.nat m.2.2.1.val,.nat m.2.2.2.val,
        tripleValue20 (paletteTriple20 p),pairsVal s.tables] 46 :=
    Evals.cons (Eval.fst (Eval.var rfl))
      (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
      (Evals.cons (Eval.fst (Eval.fst (Eval.var rfl)))
      (Evals.cons (Eval.snd (Eval.fst (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.snd (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))
      (Evals.cons (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.nil _)))))))))
  have paid:=uCost.trans (Nat.mul_le_mul_left (quotientTablesProgram20.length+1)
    (cCost.trans (quotient_cell_polynomial20 s ht)))
  rw [←Nat.mul_assoc] at paid
  have positive : 0<(quotientForbiddenC19 s x y p m).2 := by
    change 0<(Costed.allM (quotientExternalC19 s x y p m)
      ((List.finRange (k+1)).product (List.finRange (k+1)))).2+scalarCost .eq m.1.val m.2.2.1.val+6
    omega
  have scalar : 46+tu+code.length+1≤quotientAdapterFactor20 (k+1) := by
    unfold quotientAdapterFactor20
    dsimp only [code] at *
    omega
  exact ⟨46+tu+code.length+1,Eval.call args (show lookup code 9628=some quotientCellBody20 from rfl) lifted,
    scalar.trans (Nat.le_mul_of_pos_right _ positive)⟩

theorem quotient_key_execution20 {k : Nat} (code : Program) (m : ClosureMove k) (ctx : Value) :
    BoundedRun code [quadVal19 m,ctx] quotientKeyBody20 (pairVal (quotientKeyC19 m).1)
      (20*(quotientKeyC19 m).2) := by
  let env:=[quadVal19 m,ctx]
  have size3 : (3:Nat).size=2 := by
    change Nat.size (Nat.bit true 1)=2
    rw [Nat.size_bit (by decide),Nat.size_one]
  have u : Eval code env (keyExpr19 (.fst (.fst (.var 0))) (.snd (.fst (.var 0))))
      (.nat (atomKey19 m.1 m.2.1))
      (9+scalarCost .mul 3 m.1.val+scalarCost .add (3*m.1.val) m.2.1.val) := by
    convert Eval.bin .add (Eval.bin .mul (Eval.lit env 3) (Eval.fst (Eval.fst (Eval.var (p:=code) (env:=env) (i:=0) rfl))))
      (Eval.snd (Eval.fst (Eval.var (p:=code) (env:=env) (i:=0) rfl))) using 1 <;>
      simp only [keyExpr19,atomKey19,evalOp,size3] <;> omega
  have v : Eval code env (keyExpr19 (.fst (.snd (.var 0))) (.snd (.snd (.var 0))))
      (.nat (atomKey19 m.2.2.1 m.2.2.2))
      (9+scalarCost .mul 3 m.2.2.1.val+scalarCost .add (3*m.2.2.1.val) m.2.2.2.val) := by
    convert Eval.bin .add (Eval.bin .mul (Eval.lit env 3) (Eval.fst (Eval.snd (Eval.var (p:=code) (env:=env) (i:=0) rfl))))
      (Eval.snd (Eval.snd (Eval.var (p:=code) (env:=env) (i:=0) rfl))) using 1 <;>
      simp only [keyExpr19,atomKey19,evalOp,size3] <;> omega
  refine ⟨_,Eval.pair u v,?_⟩
  unfold quotientKeyC19
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
