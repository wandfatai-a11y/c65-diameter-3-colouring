import SmallDiameterColoring.C65GainOrdinaryEmbeddingRAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.SAT Physical19 FiniteQuotient18
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

-- [new k,x,y,old edges,old domains]
def ordinaryQuotientBody20 : Expr := .letE (.bin .add (.var 0) (.lit 1))
  (.letE (.call 9645 [.var 0,.var 4,.var 5])
    (.letE (.call 9641 [.var 2,.var 3,.var 4,tripleExpr20 (0,1,2),.fst (.var 0),.snd (.var 0)])
      (.letE (.call 9606 [.var 3,.snd (.var 0)]) (.pair (.var 0) (.fst (.var 1))))))

def ordinaryChildBody20 : Expr := .letE (.call 9646 [.var 0,.var 1,.var 2,.var 3,.var 4])
  (.letE (.call 13 [.fst (.var 0),.snd (.var 0),.var 1])
    (.ite (.isnil (.var 0)) .nil (.pair (.pair (.fst (.var 1)) (.fst (.var 0))) .nil)))

def ordinaryQuotientExtra20 : Program :=
  [(1,eligibleBody),(2,findBody),(5,saturateBody),(13,normalizeBody),
   (9646,ordinaryQuotientBody20),(9647,ordinaryChildBody20)]
def ordinaryQuotientProgram20 : Program := ordinaryEmbeddingProgram20++ordinaryQuotientExtra20

theorem ordinary_quotient_preserves_merge20 : PreservesLookup20 mergeProgram20 ordinaryQuotientProgram20 := by
  intro label body found
  exact append_preserves_lookup20 ordinaryEmbeddingProgram20 ordinaryQuotientExtra20 label body
    (append_preserves_lookup20 mergeProgram20 ordinaryEmbeddingExtra20 label body found)

theorem ordinary_quotient_preserves_shadow20 : PreservesLookup20 shadowProgram20 ordinaryQuotientProgram20 := by
  let extra:=[(9607,preferredTotalBody20)]++reductionProgram15++gainTerminalExtra20++gainFinalExtra20++
    quotientQueryExtra20++externalExtra20++externalScanExtra20++quotientCellExtra20++quotientTablesExtra20++
    unaryScanExtra20++quotientDomainExtra20++atomsExtra20++quotientDomainsExtra20++mergeExtra20++
    ordinaryEmbeddingExtra20++ordinaryQuotientExtra20
  have code : shadowProgram20++extra=ordinaryQuotientProgram20 := by
    simp only [extra,ordinaryQuotientProgram20,ordinaryEmbeddingProgram20,mergeProgram20,quotientDomainsProgram20,
      atomsProgram20,quotientDomainProgram20,unaryScanProgram20,quotientTablesProgram20,quotientCellProgram20,
      externalScanProgram20,externalProgram20,quotientQueryProgram20,gainFinalProgram20,gainTerminalProgram20,
      gainSupportProgram20,List.append_assoc]
  rw [←code]
  exact append_preserves_lookup20 shadowProgram20 extra

def ordinaryQuotientFee20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (x y : Fin (k+1)) : Nat :=
  (ordinaryQuotientProgram20.length+1)*(ordinaryEmbeddingFee20 G+
    quotientPhysicalFee20 (ordinaryFlat20 G s) x y identityPaletteData20+1000000000000000*(k+3)^8)+
    scalarCost .add k 1+3*ordinaryQuotientProgram20.length+200

theorem ordinary_quotient_execution20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (x y : Fin (k+1)) (ne : x≠y) (nonadj : ¬G.graph.Adj x y)
    (hl : s.length≤3*(k+1)) (he : G.edges.length≤(k+1)*(k+1)) :
    BoundedRun ordinaryQuotientProgram20 [.nat k,.nat x.val,.nat y.val,edgesVal G,stateVal s]
      ordinaryQuotientBody20 (.pair (edgesVal (quotientGraph18 G x y ne)) (stateVal (quotientState18 s x y ne)))
      (ordinaryQuotientFee20 G s x y) := by
  let code:=ordinaryQuotientProgram20
  let flat:=ordinaryFlat20 G s
  let raw:=(quotientC19 flat x y ne identityPaletteData20).1
  let env0:=[Value.nat k,.nat x.val,.nat y.val,edgesVal G,stateVal s]
  let env1:=Value.nat (k+1)::env0
  let env2:=flatValue20 flat::env1
  let env3:=flatValue20 raw::env2
  let env4:=edgesVal (shadowGraph20 raw)::env3
  have size : Eval code env0 (.bin .add (.var 0) (.lit 1)) (.nat (k+1)) (3+scalarCost .add k 1) := by
    simpa only [evalOp,Nat.size_one] using Eval.bin .add (Eval.var (p:=code) (env:=env0) (i:=0) rfl) (Eval.lit env0 1)
  obtain ⟨te,embedded,eCost⟩:=ordinary_embedding_execution20 G s he
  obtain ⟨teu,embedRun,euCost⟩:=eval_append20 ordinaryQuotientExtra20 embedded
  have eArgs : Evals code env1 [.var 0,.var 4,.var 5] [.nat (k+1),edgesVal G,stateVal s] 16 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have eCall:=Eval.call eArgs (show lookup code 9645=some ordinaryEmbeddingBody20 from rfl) embedRun
  have shape:=ordinary_flat_shape20 G s hl
  obtain ⟨tq,quoted,qCost⟩:=quotient_physical_execution20 flat x y ne identityPaletteData20 shape.1 shape.2.1 shape.2.2
  obtain ⟨tqu,quotientRun,quCost⟩:=eval_transport20 ordinary_quotient_preserves_merge20 quoted
  have identity : Eval code env2 (tripleExpr20 (0,1,2)) (tripleValue20 (paletteTriple20 identityPaletteData20)) 8 := by
    have literal:=triple_literal_execution20 code env2 (0,1,2)
    have size2 : (2:Nat).size=2 := by
      change Nat.size (Nat.bit false 1)=2
      rw [Nat.size_bit (by decide),Nat.size_one]
    change Eval code env2 (tripleExpr20 (0,1,2)) (tripleValue20 (0,1,2)) ((0:Nat).size+(1:Nat).size+(2:Nat).size+5) at literal
    simpa only [Nat.size_zero,Nat.size_one,size2] using literal
  have qArgs : Evals code env2 [.var 2,.var 3,.var 4,tripleExpr20 (0,1,2),.fst (.var 0),.snd (.var 0)]
      [.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 identityPaletteData20),stateVal flat.domains,pairsVal flat.tables] 31 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons identity (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))))))
  have qCall:=Eval.call qArgs (show lookup code 9641=some quotientBody20 from rfl) quotientRun
  have rawShape:=quotient_shape19 flat x y ne identityPaletteData20
  obtain ⟨ts,shadow,sCost⟩:=shadow_construction_execution20 raw rawShape.2.2 rawShape.2.1
  obtain ⟨tsu,shadowRun,suCost⟩:=eval_transport20 ordinary_quotient_preserves_shadow20 shadow
  have sArgs : Evals code env3 [.var 3,.snd (.var 0)] [.nat k,pairsVal raw.tables] 9 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
  have sCall:=Eval.call sArgs (show lookup code 9606=some shadowBody20 from rfl) shadowRun
  have returned : Eval code env4 (.pair (.var 0) (.fst (.var 1)))
      (.pair (edgesVal (quotientGraph18 G x y ne)) (stateVal (quotientState18 s x y ne))) 5 := by
    have domains : raw.domains=quotientState18 s x y ne:=ordinary_raw_domains20 G s x y ne nonadj
    have edges : (shadowGraph20 raw).edges=quotientEdges18 G x y ne:=ordinary_raw_shadow_edges20 G s x y ne nonadj
    have ret:=Eval.pair (Eval.var (p:=code) (env:=env4) (i:=0) rfl) (Eval.fst (Eval.var (p:=code) (env:=env4) (i:=1) rfl))
    simpa only [edgesVal,domains,edges] using ret
  have ep:=euCost.trans (Nat.mul_le_mul_left (code.length+1) eCost)
  have qp:=quCost.trans (Nat.mul_le_mul_left (code.length+1) qCost)
  have sp:=suCost.trans (Nat.mul_le_mul_left (code.length+1) sCost)
  have sum:=Nat.add_le_add (Nat.add_le_add ep qp) sp
  rw [←Nat.mul_add,←Nat.mul_add] at sum
  refine ⟨(3+scalarCost .add k 1)+((16+teu+code.length+1)+((31+tqu+code.length+1)+((9+tsu+code.length+1)+5+1)+1)+1)+1,
    Eval.letE size (Eval.letE eCall (Eval.letE qCall (Eval.letE sCall returned))),?_⟩
  unfold ordinaryQuotientFee20
  dsimp only [code,flat] at *
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
