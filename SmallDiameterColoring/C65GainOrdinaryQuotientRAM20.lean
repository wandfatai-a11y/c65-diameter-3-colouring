import SmallDiameterColoring.C65GainOrdinaryQuotient20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation Physical19 FiniteQuotient18
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem ordinary_quotient_polynomial20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (x y : Fin (k+1)) (ne : x≠y) (hl : s.length≤3*(k+1)) (he : G.edges.length≤(k+1)*(k+1)) :
    ordinaryQuotientFee20 G s x y≤10^85*(k+11)^34 := by
  have embedding:=ordinary_embedding_polynomial20 G he
  have shape:=ordinary_flat_shape20 G s hl
  have quotient:=quotient_physical_polynomial20 (ordinaryFlat20 G s) x y ne identityPaletteData20 shape.1 shape.2.1
  have arith:=Arithmetic.scalarCost_bound .add k 1 (k+3) (by omega) (by omega) (by simp only [evalOp];omega)
  have len : ordinaryQuotientProgram20.length=104:=rfl
  have expanded : ordinaryQuotientFee20 G s x y≤
      105*(10^35*(k+11)^14+10^70*(k+11)^30+1000000000000000*(k+3)^8)+
      (1+(3*(k+3)+1)^3)+3*104+200 := by
    unfold ordinaryQuotientFee20
    rw [len]
    gcongr
  apply expanded.trans
  ring_nf
  omega

def ordinaryChildValue20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (x y : Fin (k+1)) (ne : x≠y) : Value :=
  match (Exec.normalizeC (quotientGraph18 G x y ne) (quotientState18 s x y ne)).1 with
  | none => .nil
  | some t => .pair (.pair (edgesVal (quotientGraph18 G x y ne)) (stateVal t)) .nil

def ordinaryChildFee20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1)) (x y : Fin (k+1)) : Nat :=
  ordinaryQuotientFee20 G s x y+1000000000*(ordinaryQuotientProgram20.length+1)*(k+5)^10+
    2*ordinaryQuotientProgram20.length+100

theorem ordinary_child_execution20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (x y : Fin (k+1)) (ne : x≠y) (nonadj : ¬G.graph.Adj x y)
    (hl : s.length≤3*(k+1)) (he : G.edges.length≤(k+1)*(k+1)) :
    BoundedRun ordinaryQuotientProgram20 [.nat k,.nat x.val,.nat y.val,edgesVal G,stateVal s]
      ordinaryChildBody20 (ordinaryChildValue20 G s x y ne) (ordinaryChildFee20 G s x y) := by
  let code:=ordinaryQuotientProgram20
  let childG:=quotientGraph18 G x y ne
  let childS:=quotientState18 s x y ne
  let opt:=(Exec.normalizeC childG childS).1
  let env0:=[Value.nat k,.nat x.val,.nat y.val,edgesVal G,stateVal s]
  let env1:=Value.pair (edgesVal childG) (stateVal childS)::env0
  let env2:=stateOptionVal opt::env1
  obtain ⟨tq,quotient,qCost⟩:=ordinary_quotient_execution20 G s x y ne nonadj hl he
  have qArgs : Evals code env0 [.var 0,.var 1,.var 2,.var 3,.var 4]
      [.nat k,.nat x.val,.nat y.val,edgesVal G,stateVal s] 21 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
  have qCall:=Eval.call qArgs (show lookup code 9646=some ordinaryQuotientBody20 from rfl) quotient
  have shape:=quotient_shape19 (ordinaryFlat20 G s) x y ne identityPaletteData20
  have domains : childS.length≤3*k := by
    rw [ordinary_raw_domains20 G s x y ne nonadj] at shape
    exact shape.1
  have edges : childG.edges.length≤k*k := by
    have size:=shadow_edges_length20 (quotientC19 (ordinaryFlat20 G s) x y ne identityPaletteData20).1
    rw [ordinary_raw_shadow_edges20 G s x y ne nonadj] at size
    exact size
  obtain ⟨tn,normalized,nCost⟩:=normalize_operational_polynomial code rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    childG childS domains edges
  have nArgs : Evals code env1 [.fst (.var 0),.snd (.var 0),.var 1] [edgesVal childG,stateVal childS,.nat k] 10 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have nCall:=Eval.call nArgs (show lookup code 13=some normalizeBody from rfl) normalized
  have post : ∃t,Eval code env2 (.ite (.isnil (.var 0)) .nil (.pair (.pair (.fst (.var 1)) (.fst (.var 0))) .nil))
      (ordinaryChildValue20 G s x y ne) t ∧ t≤11 := by
    cases result:opt with
    | none =>
      have selected : (Exec.normalizeC (quotientGraph18 G x y ne) (quotientState18 s x y ne)).1=none:=result
      have test : Eval code env2 (.isnil (.var 0)) (.nat 1) 2 := by
        simpa only [env2,result,stateOptionVal] using Eval.isnil_nil (Eval.var (p:=code) (env:=Value.nil::env1) (i:=0) rfl)
      refine ⟨5,?_,by omega⟩
      simpa only [ordinaryChildValue20,selected,Nat.size_one] using
        Eval.ite_pos (no:=.pair (.pair (.fst (.var 1)) (.fst (.var 0))) .nil) (by decide : (1:Nat)≠0) test (Eval.nil env2)
    | some t =>
      have selected : (Exec.normalizeC (quotientGraph18 G x y ne) (quotientState18 s x y ne)).1=some t:=result
      have test : Eval code env2 (.isnil (.var 0)) (.nat 0) 2 := by
        simpa only [env2,result,stateOptionVal] using Eval.isnil_pair (Eval.var (p:=code) (env:=Value.pair (stateVal t) .nil::env1) (i:=0) rfl)
      have ret : Eval code env2 (.pair (.pair (.fst (.var 1)) (.fst (.var 0))) .nil)
          (.pair (.pair (edgesVal childG) (stateVal t)) .nil) 8 := by
        have root : Eval code env2 (.var 0) (.pair (stateVal t) .nil) 1 := by
          simpa only [env2,result,stateOptionVal] using Eval.var (p:=code) (env:=Value.pair (stateVal t) .nil::env1) (i:=0) rfl
        exact Eval.pair (Eval.pair (Eval.fst (Eval.var rfl)) (Eval.fst root)) (Eval.nil _)
      refine ⟨11,?_,by omega⟩
      simpa only [ordinaryChildValue20,selected] using Eval.ite_zero (yes:=.nil) test ret
  obtain ⟨tp,post,pCost⟩:=post
  refine ⟨(21+tq+code.length+1)+((10+tn+code.length+1)+tp+1)+1,
    Eval.letE qCall (Eval.letE nCall post),?_⟩
  unfold ordinaryChildFee20
  dsimp only [code] at *
  omega

theorem ordinary_child_polynomial20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (x y : Fin (k+1)) (ne : x≠y) (hl : s.length≤3*(k+1)) (he : G.edges.length≤(k+1)*(k+1)) :
    ordinaryChildFee20 G s x y≤10^95*(k+11)^36 := by
  have quotient:=ordinary_quotient_polynomial20 G s x y ne hl he
  have len : ordinaryQuotientProgram20.length=104:=rfl
  have expanded : ordinaryChildFee20 G s x y≤10^85*(k+11)^34+1000000000*105*(k+5)^10+2*104+100 := by
    unfold ordinaryChildFee20
    rw [len]
    omega
  apply expanded.trans
  ring_nf
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
