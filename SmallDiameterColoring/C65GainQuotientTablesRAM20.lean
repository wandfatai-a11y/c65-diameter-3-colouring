import SmallDiameterColoring.C65GainQuotientTablePrograms20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 Physical19 Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def quotientTablesFee20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19) : Nat :=
  (quotientTablesProgram20.length+1)*100000*(k+3)^5+
    (loopFactor quotientTablesProgram20 (quotientAdapterFactor20 (k+1))+loopFactor quotientTablesProgram20 20)*
      ((quotientTablesC19 s x y p).2+1)+scalarCost .add k 1+3*quotientTablesProgram20.length+100

theorem quotient_tables_execution20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19)
    (ht : s.tables.length≤9*(k+1)*(k+1))
    (bound : ∀z∈s.tables,z.1≤3*(k+1)+3 ∧ z.2≤3*(k+1)+3) :
    BoundedRun quotientTablesProgram20 [.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),pairsVal s.tables]
      quotientTablesBody20 (pairsVal (quotientTablesC19 s x y p).1) (quotientTablesFee20 s x y p) := by
  let code:=quotientTablesProgram20
  let f:=quotientForbiddenC19 s x y p
  let selected:=Costed.filterM f (closureMoves k)
  let encoded:=Costed.mapM quotientKeyC19 selected.1
  let env0:=[Value.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),pairsVal s.tables]
  let env1:=quadListVal19 (closureMoves k)::env0
  let env2:=quadListVal19 selected.1::env1
  have preserve : PreservesLookup20 completeClosureProgram19 code := by
    intro label body found
    exact append_preserves_lookup20 quotientCellProgram20 quotientTablesExtra20 label body
      (quotient_cell_preserves_generator20 label body found)
  obtain ⟨tg,generated,gCost⟩:=eval_transport20 preserve (candidates_execution19 k)
  have gBound:=gCost.trans (Nat.mul_le_mul_left (code.length+1) (candidates_polynomial19 k))
  rw [←Nat.mul_assoc] at gBound
  have genArgs : Evals code env0 [.var 0] [.nat k] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have genCall:=Eval.call genArgs (show lookup code 9007=some candidatesBody19 from rfl) generated
  obtain ⟨tf,filtered,fCost⟩:=filter_loop_execution code 9630 9629 quotientCellAdapterBody20 rfl rfl
    quadVal19 f (closureMoves k) (quotientContext20 s x y p) (quotientAdapterFactor20 (k+1))
    (fun m _ => quotient_adapter_execution20 s x y p ht bound m)
  have nextSize : Eval code env1 (.bin .add (.var 1) (.lit 1)) (.nat (k+1))
      (4+scalarCost .add k 1) := by
    simpa only [evalOp,Nat.size_one] using Eval.bin .add (Eval.var (p:=code) (env:=env1) (i:=1) rfl) (Eval.lit env1 1)
  have context : Eval code env1
      (.pair (.bin .add (.var 1) (.lit 1)) (.pair (.var 2) (.pair (.var 3) (.pair (.var 4) (.var 5)))))
      (quotientContext20 s x y p) (26+scalarCost .add k 1) := by
    convert Eval.pair nextSize (Eval.pair (Eval.var (p:=code) (env:=env1) (i:=2) rfl)
      (Eval.pair (Eval.var (p:=code) (env:=env1) (i:=3) rfl)
        (Eval.pair (Eval.var (p:=code) (env:=env1) (i:=4) rfl) (Eval.var (p:=code) (env:=env1) (i:=5) rfl)))) using 1 <;> omega
  have filterArgs : Evals code env1 [.var 0,
      .pair (.bin .add (.var 1) (.lit 1)) (.pair (.var 2) (.pair (.var 3) (.pair (.var 4) (.var 5))))]
      [quadListVal19 (closureMoves k),quotientContext20 s x y p] (30+scalarCost .add k 1) := by
    convert Evals.cons (Eval.var (p:=code) (env:=env1) (i:=0) rfl) (Evals.cons context (Evals.nil _)) using 1 <;> omega
  have filterCall:=Eval.call filterArgs (show lookup code 9630=some (filterLoopBody 9630 9629) from rfl) filtered
  obtain ⟨tm,mapped,mCost⟩:=map_loop_execution code 9632 9631 quotientKeyBody20 rfl rfl
    quadVal19 pairVal quotientKeyC19 selected.1 .nil 20 (fun m _ => quotient_key_execution20 code m .nil)
  have mapArgs : Evals code env2 [.var 0,.nil] [quadListVal19 selected.1,.nil] 5 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.nil _) (Evals.nil _))
  have mapCall:=Eval.call mapArgs (show lookup code 9632=some (mapLoopBody 9632 9631) from rfl) mapped
  have selectLe : selected.2≤(quotientTablesC19 s x y p).2 := by
    change selected.2≤selected.2+encoded.2+4
    omega
  have encodedLe : encoded.2≤(quotientTablesC19 s x y p).2 := by
    change encoded.2≤selected.2+encoded.2+4
    omega
  have paidF:=fCost.trans (Nat.mul_le_mul_left (loopFactor code (quotientAdapterFactor20 (k+1))) selectLe)
  have paidM:=mCost.trans (Nat.mul_le_mul_left (loopFactor code 20) encodedLe)
  have paidSum:=Nat.add_le_add paidF paidM
  rw [←Nat.add_mul] at paidSum
  have paidAll:=paidSum.trans (Nat.mul_le_mul_left _ (Nat.le_succ (quotientTablesC19 s x y p).2))
  simp only [Nat.succ_eq_add_one] at paidAll
  refine ⟨(3+tg+code.length+1)+((30+scalarCost .add k 1+tf+code.length+1)+(5+tm+code.length+1)+1)+1,?_,?_⟩
  · exact Eval.letE genCall (Eval.letE filterCall mapCall)
  · unfold quotientTablesFee20
    dsimp only [code] at *
    omega

theorem quotient_tables_polynomial20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (p : PaletteWords19) (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1)) :
    quotientTablesFee20 s x y p≤10000000000000000000000000000000000000000*(k+11)^22 := by
  have source:=quotient_cost19 s x y ne p hl ht
  have table : (quotientTablesC19 s x y p).2≤1000000000*(k+4)^10 := by
    change (quotientDomainsC19 s x y p).2+(quotientTablesC19 s x y p).2+100*(k+4)^3≤_ at source
    omega
  have arith:=Arithmetic.scalarCost_bound .add k 1 (k+3) (by omega) (by omega) (by simp only [evalOp];omega)
  have len : quotientTablesProgram20.length=86:=rfl
  unfold quotientTablesFee20
  have expanded :
      (quotientTablesProgram20.length+1)*100000*(k+3)^5+
      (loopFactor quotientTablesProgram20 (quotientAdapterFactor20 (k+1))+loopFactor quotientTablesProgram20 20)*
        ((quotientTablesC19 s x y p).2+1)+scalarCost .add k 1+3*quotientTablesProgram20.length+100≤
      87*100000*(k+3)^5+
      ((87*100000000000000000000*(k+1+10)^10+86+100+4*86+100)+(20+4*86+100))*
        (1000000000*(k+4)^10+1)+(1+(3*(k+3)+1)^3)+3*86+100 := by
    unfold loopFactor quotientAdapterFactor20
    rw [len]
    gcongr
  apply expanded.trans
  ring_nf
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
