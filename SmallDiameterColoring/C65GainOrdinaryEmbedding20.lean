import SmallDiameterColoring.C65GainOrdinaryBridge20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def ordinaryCellC20 {n : Nat} (G : EGraph n) (m : ClosureMove n) : Costed.Run Bool :=
  let edge:=memC (m.1,m.2.2.1) G.edges
  (decide (m.2.1=m.2.2.2)&&edge.1,edge.2+scalarCost .eq m.2.1.val m.2.2.2.val+6)

theorem ordinary_cell_source20 {n : Nat} (G : EGraph n) (s : State n) (m : ClosureMove n) :
    (ordinaryCellC20 G m).1=decide ((m.2.1,m.2.2.2)∈(ordinary G.graph (ordinaryLists20 s)).forbidden m.1 m.2.2.1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ordinaryCellC20,Bool.and_eq_true,decide_eq_true_eq,memC_result,ordinary_table_mem20]
  exact and_comm

def ordinaryCellBody20 : Expr :=
  .ite (.bin .eq (.snd (.fst (.var 0))) (.snd (.snd (.var 0))))
    (.call 0 [.pair (.fst (.fst (.var 0))) (.fst (.snd (.var 0))),.var 1]) (.lit 0)

-- Input [n,edge list,domain list]. The domain list is shared unchanged; the
-- entire forbidden table is generated, filtered and encoded by closed code.
def ordinaryEmbeddingBody20 : Expr := .letE (.call 9007 [.var 0])
  (.letE (.call 9644 [.var 0,.var 2])
    (.letE (.call 9632 [.var 0,.nil]) (.pair (.var 5) (.var 0))))
def ordinaryEmbeddingExtra20 : Program :=
  [(9643,ordinaryCellBody20),(9644,filterLoopBody 9644 9643),(9645,ordinaryEmbeddingBody20)]
def ordinaryEmbeddingProgram20 : Program := mergeProgram20++ordinaryEmbeddingExtra20
def ordinaryCellFactor20 (n : Nat) : Nat := 10000000000*(ordinaryEmbeddingProgram20.length+1)*(n+10)^5

theorem ordinary_cell_execution20 {n : Nat} (G : EGraph n) (he : G.edges.length≤n*n) (m : ClosureMove n) :
    BoundedRun ordinaryEmbeddingProgram20 [quadVal19 m,edgesVal G] ordinaryCellBody20
      (boolVal (ordinaryCellC20 G m).1) (ordinaryCellFactor20 n*(ordinaryCellC20 G m).2) := by
  let code:=ordinaryEmbeddingProgram20
  let env:=[quadVal19 m,edgesVal G]
  let fee:=memFactor code (n+3)*(G.edges.length+1)+(1+(3*(n+3)+1)^3)+code.length+100
  have ca:=m.2.1.isLt;have cb:=m.2.2.2.isLt
  have scalar:=Arithmetic.scalarCost_bound .eq m.2.1.val m.2.2.2.val (n+3) (by omega) (by omega)
    (by simp only [evalOp];split <;> omega)
  have tested : Eval code env (.bin .eq (.snd (.fst (.var 0))) (.snd (.snd (.var 0))))
      (.nat (evalOp .eq m.2.1.val m.2.2.2.val)) (6+scalarCost .eq m.2.1.val m.2.2.2.val) :=
    Eval.bin .eq (Eval.snd (Eval.fst (Eval.var rfl))) (Eval.snd (Eval.snd (Eval.var rfl)))
  have raw : ∃t,Eval code env ordinaryCellBody20 (boolVal (ordinaryCellC20 G m).1) t ∧ t≤fee := by
    by_cases same:m.2.1=m.2.2.2
    · have values:=congrArg Fin.val same
      have cond : Eval code env (.bin .eq (.snd (.fst (.var 0))) (.snd (.snd (.var 0)))) (.nat 1)
          (6+scalarCost .eq m.2.1.val m.2.2.2.val) := by simpa only [evalOp,values,ite_true] using tested
      have hu:=m.1.isLt;have hv:=m.2.2.1.isLt
      obtain ⟨tm,member,mCost⟩:=memPair_body_execution code (show lookup code 0=some memPairBody from rfl)
        (indexPair (m.1,m.2.2.1)) (G.edges.map indexPair) (n+3) (by dsimp only [indexPair];omega) (by
          intro edge h
          obtain ⟨⟨u,v⟩,_,rfl⟩:=List.mem_map.mp h
          have hu:=u.isLt;have hv:=v.isLt
          dsimp only [indexPair];omega)
      rw [memC_indexPair] at member mCost
      have args : Evals code env [.pair (.fst (.fst (.var 0))) (.fst (.snd (.var 0))),.var 1]
          [pairVal (indexPair (m.1,m.2.2.1)),edgesVal G] 12 :=
        Evals.cons (Eval.pair (Eval.fst (Eval.fst (Eval.var rfl))) (Eval.fst (Eval.snd (Eval.var rfl))))
          (Evals.cons (Eval.var rfl) (Evals.nil _))
      have called:=Eval.call args (show lookup code 0=some memPairBody from rfl) member
      refine ⟨(6+scalarCost .eq m.2.1.val m.2.2.2.val)+(12+tm+code.length+1)+1+1,?_,?_⟩
      · simpa only [ordinaryCellBody20,ordinaryCellC20,same,decide_true,Bool.true_and,Nat.size_one] using
          Eval.ite_pos (no:=.lit 0) (by decide : (1:Nat)≠0) cond called
      · have paid:=mCost.trans (Nat.mul_le_mul_left (memFactor code (n+3)) (memC_bound (m.1,m.2.2.1) G.edges))
        dsimp only [fee]
        omega
    · have values : m.2.1.val≠m.2.2.2.val:=fun h => same (Fin.ext h)
      have cond : Eval code env (.bin .eq (.snd (.fst (.var 0))) (.snd (.snd (.var 0)))) (.nat 0)
          (6+scalarCost .eq m.2.1.val m.2.2.2.val) := by simpa only [evalOp,if_neg values] using tested
      refine ⟨(6+scalarCost .eq m.2.1.val m.2.2.2.val)+1+1,?_,?_⟩
      · simpa only [ordinaryCellBody20,ordinaryCellC20,same,decide_false,Bool.false_and,boolVal,ite_false,Nat.size_zero] using
          Eval.ite_zero (yes:=.call 0 [.pair (.fst (.fst (.var 0))) (.fst (.snd (.var 0))),.var 1]) cond (Eval.lit env 0)
      · dsimp only [fee];omega
  obtain ⟨t,run,cost⟩:=raw
  have len : code.length=98:=rfl
  have feePoly : fee≤ordinaryCellFactor20 n := by
    have upper : fee≤memFactor code (n+3)*(n*n+1)+(1+(3*(n+3)+1)^3)+code.length+100 := by
      dsimp only [fee];gcongr
    apply upper.trans
    unfold ordinaryCellFactor20 memFactor eqBudget
    change _≤10000000000*(code.length+1)*(n+10)^5
    rw [len]
    ring_nf
    omega
  have positive : 0<(ordinaryCellC20 G m).2 := by
    change 0<(memC (m.1,m.2.2.1) G.edges).2+scalarCost .eq m.2.1.val m.2.2.2.val+6
    omega
  exact ⟨t,run,(cost.trans feePoly).trans (Nat.le_mul_of_pos_right _ positive)⟩

theorem ordinary_embedding_tables_source20 {n : Nat} (G : EGraph n) (s : State n) :
    (Costed.mapM quotientKeyC19 (Costed.filterM (ordinaryCellC20 G) (closureMoves n)).1).1=
      (ordinaryFlat20 G s).tables := by
  simp only [Costed.mapM_value,Costed.filterM_value,quotientKeyC19,ordinaryFlat20,explicitTables19]
  congr 1
  apply List.filter_congr
  intro m member
  exact ordinary_cell_source20 G s m

end SmallDiameterColoring.D3C65.Gain.Physical20
