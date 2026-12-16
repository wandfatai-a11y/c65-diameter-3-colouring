import SmallDiameterColoring.C65GainOrdinaryEmbedding20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def ordinaryEmbeddingFee20 {n : Nat} (G : EGraph n) : Nat :=
  let selected:=Costed.filterM (ordinaryCellC20 G) (closureMoves n)
  (ordinaryEmbeddingProgram20.length+1)*100000*(n+3)^5+
    loopFactor ordinaryEmbeddingProgram20 (ordinaryCellFactor20 n)*selected.2+
    loopFactor ordinaryEmbeddingProgram20 20*(Costed.mapM quotientKeyC19 selected.1).2+
    3*ordinaryEmbeddingProgram20.length+100

theorem ordinary_embedding_execution20 {n : Nat} (G : EGraph n) (s : State n) (he : G.edges.length≤n*n) :
    BoundedRun ordinaryEmbeddingProgram20 [.nat n,edgesVal G,stateVal s] ordinaryEmbeddingBody20
      (flatValue20 (ordinaryFlat20 G s)) (ordinaryEmbeddingFee20 G) := by
  let code:=ordinaryEmbeddingProgram20
  let selected:=Costed.filterM (ordinaryCellC20 G) (closureMoves n)
  let encoded:=Costed.mapM quotientKeyC19 selected.1
  let env0:=[Value.nat n,edgesVal G,stateVal s]
  let env1:=quadListVal19 (closureMoves n)::env0
  let env2:=quadListVal19 selected.1::env1
  let env3:=pairsVal encoded.1::env2
  have preserve : PreservesLookup20 completeClosureProgram19 code := by
    intro label body found
    exact append_preserves_lookup20 mergeProgram20 ordinaryEmbeddingExtra20 label body
      (merge_preserves_closure20 label body found)
  obtain ⟨tg,generated,gCost⟩:=eval_transport20 preserve (candidates_execution19 n)
  have gBound:=gCost.trans (Nat.mul_le_mul_left (code.length+1) (candidates_polynomial19 n))
  rw [←Nat.mul_assoc] at gBound
  have genArgs : Evals code env0 [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have genCall:=Eval.call genArgs (show lookup code 9007=some candidatesBody19 from rfl) generated
  obtain ⟨tf,filtered,fCost⟩:=filter_loop_execution code 9644 9643 ordinaryCellBody20 rfl rfl quadVal19
    (ordinaryCellC20 G) (closureMoves n) (edgesVal G) (ordinaryCellFactor20 n)
    (fun m _ => ordinary_cell_execution20 G he m)
  have fArgs : Evals code env1 [.var 0,.var 2] [quadListVal19 (closureMoves n),edgesVal G] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have fCall:=Eval.call fArgs (show lookup code 9644=some (filterLoopBody 9644 9643) from rfl) filtered
  obtain ⟨tm,mapped,mCost⟩:=map_loop_execution code 9632 9631 quotientKeyBody20 rfl rfl
    quadVal19 pairVal quotientKeyC19 selected.1 .nil 20 (fun m _ => quotient_key_execution20 code m .nil)
  have mArgs : Evals code env2 [.var 0,.nil] [quadListVal19 selected.1,.nil] 5 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.nil _) (Evals.nil _))
  have mCall:=Eval.call mArgs (show lookup code 9632=some (mapLoopBody 9632 9631) from rfl) mapped
  have returned : Eval code env3 (.pair (.var 5) (.var 0)) (flatValue20 (ordinaryFlat20 G s)) 8 := by
    change Eval code env3 (.pair (.var 5) (.var 0)) (.pair (stateVal s) (pairsVal (ordinaryFlat20 G s).tables)) 8
    rw [←ordinary_embedding_tables_source20 G s]
    exact Eval.pair (Eval.var rfl) (Eval.var rfl)
  refine ⟨(3+tg+code.length+1)+((7+tf+code.length+1)+((5+tm+code.length+1)+8+1)+1)+1,
    Eval.letE genCall (Eval.letE fCall (Eval.letE mCall returned)),?_⟩
  unfold ordinaryEmbeddingFee20
  dsimp only [code,selected,encoded] at *
  omega

theorem ordinary_embedding_polynomial20 {n : Nat} (G : EGraph n) (he : G.edges.length≤n*n) :
    ordinaryEmbeddingFee20 G≤10^35*(n+10)^14 := by
  let cap:=1+(3*(n+3)+1)^3
  have filtered:=Costed.filterM_bound (ordinaryCellC20 G) (closureMoves n) (n*n+cap+7) (by
    intro m member
    have edge:=memC_bound (m.1,m.2.2.1) G.edges
    have ha:=m.2.1.isLt;have hb:=m.2.2.2.isLt
    have scalar:=Arithmetic.scalarCost_bound .eq m.2.1.val m.2.2.2.val (n+3) (by omega) (by omega)
      (by simp only [evalOp];split <;> omega)
    dsimp only [ordinaryCellC20,cap]
    omega)
  let selected:=(Costed.filterM (ordinaryCellC20 G) (closureMoves n)).1
  have size : selected.length≤9*n*n := by
    dsimp only [selected]
    rw [Costed.filterM_value]
    exact (List.length_filter_le _ _).trans (by rw [closureMoves_length])
  have mapped:=Costed.mapM_bound quotientKeyC19 selected (4*scanTariff19 (n+1)+6)
    (fun m _ => quotientKey_cost19 m)
  have mapBound : (Costed.mapM quotientKeyC19 selected).2≤(9*n*n)*(4*scanTariff19 (n+1)+9)+1 :=
    mapped.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) 1)
  rw [closureMoves_length] at filtered
  have len : ordinaryEmbeddingProgram20.length=98:=rfl
  have expanded : ordinaryEmbeddingFee20 G≤99*100000*(n+3)^5+
      (10000000000*99*(n+10)^5+4*98+100)*((9*n*n)*(n*n+cap+7+4)+1)+
      (20+4*98+100)*((9*n*n)*(4*scanTariff19 (n+1)+9)+1)+3*98+100 := by
    unfold ordinaryEmbeddingFee20 loopFactor ordinaryCellFactor20
    rw [len]
    dsimp only
    gcongr
  apply expanded.trans
  dsimp only [cap]
  unfold scanTariff19
  ring_nf
  omega

theorem ordinary_flat_shape20 {n : Nat} (G : EGraph n) (s : State n) (hl : s.length≤3*n) :
    (ordinaryFlat20 G s).domains.length≤3*n ∧ (ordinaryFlat20 G s).tables.length≤9*n*n ∧
    ∀z∈(ordinaryFlat20 G s).tables,z.1≤3*n+3 ∧ z.2≤3*n+3 := by
  refine ⟨hl,(flatten_lengths19 (ordinary G.graph (ordinaryLists20 s))).2,?_⟩
  intro z member
  have bound:=flatten_indices19 (ordinary G.graph (ordinaryLists20 s)) z member
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
