import SmallDiameterColoring.C65IdentitySemantics22

namespace SmallDiameterColoring.D3C65.Identity22
open Exec D3 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open Gain Gain.Physical19 Gain.Physical20 Gain.Control21
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
noncomputable section

def program22 : Program := gainControlProgram21

theorem quotient_catalog22 : PreservesLookup20 ordinaryQuotientProgram20 program22 := by
  have equation : gainChooseProgram20=ordinaryQuotientProgram20++
      (gainB1Extra20++gainOtherChildrenExtra20++gainChooseExtra20) := by
    simp only [gainChooseProgram20,gainOtherChildrenProgram20,gainB1Program20,List.append_assoc]
  intro label body found
  apply gain_control_node_preservation21 label body
  apply node_preserves_macro21 label body
  apply macro_entry_gain_preservation21 label body
  rw [equation]
  exact append_preserves_lookup20 _ _ label body found

theorem embedding_catalog22 : PreservesLookup20 ordinaryEmbeddingProgram20 program22 := by
  intro label body found
  exact quotient_catalog22 label body (append_preserves_lookup20 _ ordinaryQuotientExtra20 label body found)

def propagationFee22 (n : Nat) : Nat :=
  (program22.length+1)*100000000*(ordinaryQuotientProgram20.length+1)*(n+5)^10

theorem propagation_execution22 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun program22 [edgesVal G,stateVal s,.nat n] saturateBody
      (stateVal (saturate G s)) (propagationFee22 n) := by
  obtain ⟨t,ev,paid⟩:=saturate_source_execution ordinaryQuotientProgram20
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl G s
  rw [saturateC_result] at ev
  have count:=Ordinary19.propagate_count19 G s (Nat.le_refl n) hs he
  change (saturateC G s).2≤1000*(n+5)^5 at count
  have factor:=saturateFactor_polynomial ordinaryQuotientProgram20 n
  have total:=paid.trans (Nat.mul_le_mul factor count)
  have bound:t≤100000000*(ordinaryQuotientProgram20.length+1)*(n+5)^10 := by
    apply total.trans
    exact le_of_eq (by ring)
  obtain ⟨u,ev',cost⟩:=eval_transport20 quotient_catalog22 ev
  have lifted:=Nat.mul_le_mul_left (program22.length+1) bound
  exact ⟨u,ev',cost.trans (by simpa only [propagationFee22,Nat.mul_assoc] using lifted)⟩

def embeddingFee22 {n : Nat} (G : EGraph n) : Nat :=
  (program22.length+1)*ordinaryEmbeddingFee20 G

theorem embedding_execution22 {n : Nat} (G : EGraph n) (s : State n)
    (he : G.edges.length≤n*n) :
    BoundedRun program22 [.nat n,edgesVal G,stateVal s] ordinaryEmbeddingBody20
      (flatValue20 (ordinaryFlat20 G s)) (embeddingFee22 G) := by
  obtain ⟨t,ev,paid⟩:=ordinary_embedding_execution20 G s he
  obtain ⟨u,ev',cost⟩:=eval_transport20 embedding_catalog22 ev
  exact ⟨u,ev',cost.trans (Nat.mul_le_mul_left (program22.length+1) paid)⟩

/-- One closed entry: paid ordinary propagation, paid identity-table conversion,
then the already closed generalized algorithm. Inputs are data, not an oracle. -/
def entry22 : Expr := .letE (.call 5 [.var 0,.var 1,.var 2])
  (.letE (.call 9645 [.var 3,.var 1,.var 0])
    (.call 13109 [.var 4,.fst (.var 0),.snd (.var 0)]))

def languagePrice22 {n : Nat} (G : EGraph n) (s : State n) : Nat :=
  propagationFee22 n+embeddingFee22 G+
    gainArticlePrice21 gainControlProgram21 gainControlNodeTariff21 (transformed22 G s)+
    3*program22.length+100

theorem identity_program_execution22 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun program22 [edgesVal G,stateVal s,.nat n] entry22
      (answerVal21 (solve22 G s)) (languagePrice22 G s) := by
  let t:=saturate G s
  let flat:=ordinaryFlat20 G t
  let e0:=[edgesVal G,stateVal s,Value.nat n]
  let e1:=stateVal t::e0
  let e2:=flatValue20 flat::e1
  obtain ⟨a,prop,pa⟩:=propagation_execution22 G s hs he
  obtain ⟨b,emb,pb⟩:=embedding_execution22 G t he
  obtain ⟨c,gain,pc⟩:=gain_control_article_closed_execution21 (transformed22 G s)
    (transformed_canonical22 G s hs)
  have ap : Evals program22 e0 [.var 0,.var 1,.var 2]
      [edgesVal G,stateVal s,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have ae : Evals program22 e1 [.var 3,.var 1,.var 0]
      [.nat n,edgesVal G,stateVal t] 11 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have ag : Evals program22 e2 [.var 4,.fst (.var 0),.snd (.var 0)]
      [.nat n,stateVal flat.domains,pairsVal flat.tables] 13 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl))
      (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)))
  have l5 : lookup program22 5=some saturateBody := quotient_catalog22 _ _ rfl
  have l9645 : lookup program22 9645=some ordinaryEmbeddingBody20 := embedding_catalog22 _ _ rfl
  have l13109 : lookup program22 13109=some gainArticleBody21 := by rfl
  have callp:=Eval.call ap l5 prop
  have calle:=Eval.call ae l9645 emb
  have callg:=Eval.call ag l13109 gain
  refine ⟨_,Eval.letE callp (Eval.letE calle callg),?_⟩
  dsimp only [languagePrice22]
  omega

end
end SmallDiameterColoring.D3C65.Identity22
