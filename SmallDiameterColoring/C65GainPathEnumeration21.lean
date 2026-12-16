import SmallDiameterColoring.C65GainPathTargets21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def pathEnumerationTime21 (p : Program) (n L : Nat) : Nat :=
  Arithmetic.rangeTime p n+pathFilterTime21 p n L n+2*p.length+100

theorem path_enumeration_execution21 {n : Nat} (G : EGraph n) (s : State n)
    (hs:s.length≤3*n) (he:G.edges.length≤n*n) (v : Fin n) :
    BoundedRun pathTargetsProgram21 [edgesVal G,stateVal s,.nat v.val,.nat n] pathTargetsBody21
      (natsVal (((List.finRange n).filter (fun u => decide (Dest G s v u ∨ Dest3 G s v u))).map Fin.val))
      (pathEnumerationTime21 pathTargetsProgram21 n s.length) := by
  let p:=pathTargetsProgram21
  let env:=[edgesVal G,stateVal s,Value.nat v.val,.nat n]
  let vs:=List.finRange n
  let env1:=natsVal (vs.map Fin.val)::env
  have range:=Arithmetic.range_body_execution p rfl rfl n
  have rc:Eval p env (.call 101 [.var 3]) (natsVal (vs.map Fin.val))
      (6+Arithmetic.rangeTime p n+p.length+1) := by
    simpa only [vs,←List.map_coe_finRange n,List.map_map,Function.comp_def,natsVal]
      using Eval.call (Evals.cons (Eval.var (p:=p) (env:=env) (i:=3) rfl) (Evals.nil env))
        (show lookup p 101=some Arithmetic.rangeBody from rfl) range
  obtain ⟨tf,ef,paid⟩:=path_filter_execution21 G s hs he v vs
  have args:Evals p env1 [.var 0,exprList [.var 1,.var 2,.var 3,.lit 0,.var 4]]
      [natsVal (vs.map Fin.val),targetContext20 G s v 0] 25 := by
    simpa only [Nat.size_zero] using Evals.cons (Eval.var (p:=p) (env:=env1) (i:=0) rfl)
      (Evals.cons (Eval.pair (Eval.var (p:=p) (env:=env1) (i:=1) rfl)
        (Eval.pair (Eval.var (p:=p) (env:=env1) (i:=2) rfl)
          (Eval.pair (Eval.var (p:=p) (env:=env1) (i:=3) rfl)
            (Eval.pair (Eval.lit env1 0) (Eval.pair (Eval.var (p:=p) (env:=env1) (i:=4) rfl) (Eval.nil env1)))))) (Evals.nil env1))
  have fc:=Eval.call args (show lookup p 11003=some pathTargetsFilter21 from rfl) ef
  refine ⟨_,Eval.letE rc fc,?_⟩
  simp only [vs,List.length_finRange] at paid
  unfold pathEnumerationTime21
  dsimp only [p] at *
  omega

theorem path_targets_preserve_shadow21 : PreservesLookup20 shadowProgram20 pathTargetsProgram21 := by
  intro label body found
  have a:=ordinary_quotient_preserves_shadow20 label body found
  have b:=append_preserves_lookup20 ordinaryQuotientProgram20 gainB1Extra20 label body a
  have c:=append_preserves_lookup20 gainB1Program20 gainOtherChildrenExtra20 label body b
  have d:=append_preserves_lookup20 gainOtherChildrenProgram20 gainChooseExtra20 label body c
  have e:=append_preserves_lookup20 gainChooseProgram20 (dest3Program20++pathTargetsEntries21) label body d
  simpa only [pathTargetsProgram21,List.append_assoc] using e

def gainPathTargetsFee21 {n : Nat} (s : Flat19 n) : Nat :=
  (pathTargetsProgram21.length+1)*1000000000000000*(n+3)^8+
    pathEnumerationTime21 pathTargetsProgram21 n s.domains.length+2*pathTargetsProgram21.length+100

theorem gain_path_targets_execution21 {n : Nat} (s : Flat19 n) (v : Fin n)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun pathTargetsProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val]
      pathTargetsGainBody21 (natsVal ((pathTargetsList21 s v).map Fin.val)) (gainPathTargetsFee21 s) := by
  let p:=pathTargetsProgram21
  let env:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val]
  let env1:=edgesVal (shadowGraph20 s)::env
  obtain ⟨ts,shadow,sCost⟩:=shadow_construction_execution20 s bound ht
  obtain ⟨tu,lifted,uCost⟩:=eval_transport20 path_targets_preserve_shadow21 shadow
  have args:Evals p env [.var 0,.var 2] [.nat n,pairsVal s.tables] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env))
  have sc:=Eval.call args (show lookup p 9606=some shadowBody20 from rfl) lifted
  obtain ⟨tf,filtered,fCost⟩:=path_enumeration_execution21 (shadowGraph20 s) s.domains hl (shadow_edges_length20 s) v
  have fa:Evals p env1 [.var 0,.var 2,.var 4,.var 1]
      [edgesVal (shadowGraph20 s),stateVal s.domains,.nat v.val,.nat n] 16 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1))))
  have fc:=Eval.call fa (show lookup p 11004=some pathTargetsBody21 from rfl) filtered
  have paid:=uCost.trans (Nat.mul_le_mul_left (p.length+1) sCost)
  rw [←Nat.mul_assoc] at paid
  refine ⟨(7+tu+p.length+1)+(16+tf+p.length+1)+1,?_,?_⟩
  · simpa only [pathTargetsGainBody21,pathTargetsList21,pathTarget21] using Eval.letE sc fc
  · unfold gainPathTargetsFee21
    dsimp only [p] at *
    omega

end SmallDiameterColoring.D3C65.Gain.Physical21
