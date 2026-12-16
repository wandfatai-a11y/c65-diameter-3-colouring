import SmallDiameterColoring.C65GainChildRAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gainFindB1Fee20 {n : Nat} (s : Flat19 n) (D : Nat) : Nat :=
  (gainB1Program20.length+1)*1000000000000000*(n+3)^8+findB1Time15 gainB1Program20 n D+2*gainB1Program20.length+100

theorem gain_find_b1_execution20 {n : Nat} (s : Flat19 n) (D : Nat)
    (hl : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun gainB1Program20 [.nat n,stateVal s.domains,pairsVal s.tables,.nat D]
      gainFindB1Body20 (vertexOptionVal15 (Phase18.findB1Gain18 (decode19 s) D)) (gainFindB1Fee20 s D) := by
  let code:=gainB1Program20
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat D]
  let env1:=edgesVal (shadowGraph20 s)::env0
  obtain ⟨ts,shadow,sCost⟩:=shadow_construction_execution20 s bound ht
  have preserve : PreservesLookup20 shadowProgram20 code := by
    intro label body found
    exact append_preserves_lookup20 ordinaryQuotientProgram20 gainB1Extra20 label body
      (ordinary_quotient_preserves_shadow20 label body found)
  obtain ⟨tu,lifted,uCost⟩:=eval_transport20 preserve shadow
  have sArgs : Evals code env0 [.var 0,.var 2] [.nat n,pairsVal s.tables] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have sCall:=Eval.call sArgs (show lookup code 9606=some shadowBody20 from rfl) lifted
  obtain ⟨tf,found,fCost⟩:=findB1_source_execution15 code rfl rfl rfl rfl rfl rfl rfl rfl
    (shadowGraph20 s) s.domains hl (shadow_edges_length20 s) D
  rw [gain_find_b1_source20] at found
  have fArgs : Evals code env1 [.var 0,.var 2,.var 4,.var 1]
      [edgesVal (shadowGraph20 s),stateVal s.domains,.nat D,.nat n] 16 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))
  have fCall:=Eval.call fArgs (show lookup code 24=some findB1Body15 from rfl) found
  have paid:=uCost.trans (Nat.mul_le_mul_left (code.length+1) sCost)
  rw [←Nat.mul_assoc] at paid
  refine ⟨(7+tu+code.length+1)+(16+tf+code.length+1)+1,Eval.letE sCall fCall,?_⟩
  unfold gainFindB1Fee20
  dsimp only [code] at *
  omega

theorem gain_find_b1_polynomial20 {n : Nat} (s : Flat19 n) (D : Nat) :
    gainFindB1Fee20 s D≤10^30*(n+D.size+10)^12 := by
  have found:=findB1Time_polynomial15 gainB1Program20 n D
  have len : gainB1Program20.length=114:=rfl
  have expanded : gainFindB1Fee20 s D≤115*1000000000000000*(n+3)^8+
      100000000*115*(n+D.size+5)^8+2*114+100 := by
    unfold gainFindB1Fee20
    rw [len] at found
    rw [len]
    omega
  apply expanded.trans
  ring_nf
  omega

def gainB1Children20 {n : Nat} (s : Flat19 n) (v : Fin n) : List (Flat19 n) :=
  (List.finRange 3).map (fun c => (childC19 s v c).1)

theorem gain_b1_children_source20 {n : Nat} (s : Flat19 n) (v : Fin n) :
    (gainB1Children20 s v).map decode19=Phase18.b1ChildrenGain18 (decode19 s) v := by
  simp only [gainB1Children20,List.map_map,Function.comp_def,child_source19,Phase18.b1ChildrenGain18]

def gainB1ChildrenFee20 {n : Nat} (s : Flat19 n) : Nat := 3*gainChildFee20 s+3*gainB1Program20.length+100

theorem gain_b1_children_execution20 {n : Nat} (s : Flat19 n) (v : Fin n)
    (hl : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun gainB1Program20 [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val] gainB1ChildrenBody20
      (listVal ((gainB1Children20 s v).map flatValue20)) (gainB1ChildrenFee20 s) := by
  let code:=gainB1Program20
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val]
  let env1:=flatValue20 (childC19 s v 0).1::env0
  let env2:=flatValue20 (childC19 s v 1).1::env1
  let env3:=flatValue20 (childC19 s v 2).1::env2
  obtain ⟨t0,zero,zCost⟩:=gain_child_execution20 s v 0 hl ht bound
  obtain ⟨t1,one,oCost⟩:=gain_child_execution20 s v 1 hl ht bound
  obtain ⟨t2,two,tCost⟩:=gain_child_execution20 s v 2 hl ht bound
  have a0 : Evals code env0 [.var 0,.var 1,.var 2,.var 3,.lit 0]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val,.nat 0] 17 := by
    simpa only [Nat.size_zero] using Evals.cons (Eval.var (p:=code) (env:=env0) (i:=0) rfl)
      (Evals.cons (Eval.var (p:=code) (env:=env0) (i:=1) rfl) (Evals.cons (Eval.var (p:=code) (env:=env0) (i:=2) rfl)
        (Evals.cons (Eval.var (p:=code) (env:=env0) (i:=3) rfl) (Evals.cons (Eval.lit env0 0) (Evals.nil _)))))
  have a1 : Evals code env1 [.var 1,.var 2,.var 3,.var 4,.lit 1]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val,.nat 1] 22 := by
    simpa only [Nat.size_one] using Evals.cons (Eval.var (p:=code) (env:=env1) (i:=1) rfl)
      (Evals.cons (Eval.var (p:=code) (env:=env1) (i:=2) rfl) (Evals.cons (Eval.var (p:=code) (env:=env1) (i:=3) rfl)
        (Evals.cons (Eval.var (p:=code) (env:=env1) (i:=4) rfl) (Evals.cons (Eval.lit env1 1) (Evals.nil _)))))
  have size2 : (2:Nat).size=2 := by
    change Nat.size (Nat.bit false 1)=2
    rw [Nat.size_bit (by decide),Nat.size_one]
  have a2 : Evals code env2 [.var 2,.var 3,.var 4,.var 5,.lit 2]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val,.nat 2] 27 := by
    simpa only [size2] using Evals.cons (Eval.var (p:=code) (env:=env2) (i:=2) rfl)
      (Evals.cons (Eval.var (p:=code) (env:=env2) (i:=3) rfl) (Evals.cons (Eval.var (p:=code) (env:=env2) (i:=4) rfl)
        (Evals.cons (Eval.var (p:=code) (env:=env2) (i:=5) rfl) (Evals.cons (Eval.lit env2 2) (Evals.nil _)))))
  have c0:=Eval.call a0 (show lookup code 9648=some gainChildBody20 from rfl) zero
  have c1:=Eval.call a1 (show lookup code 9648=some gainChildBody20 from rfl) one
  have c2:=Eval.call a2 (show lookup code 9648=some gainChildBody20 from rfl) two
  have returned : Eval code env3 (.pair (.var 2) (.pair (.var 1) (.pair (.var 0) .nil)))
      (listVal ((gainB1Children20 s v).map flatValue20)) 10 := by
    have colors : List.finRange 3=[0,1,2] := by decide
    simpa only [gainB1Children20,colors,List.map_cons,List.map_nil,listVal] using
      Eval.pair (Eval.var (p:=code) (env:=env3) (i:=2) rfl)
        (Eval.pair (Eval.var (p:=code) (env:=env3) (i:=1) rfl)
          (Eval.pair (Eval.var (p:=code) (env:=env3) (i:=0) rfl) (Eval.nil _)))
  refine ⟨(17+t0+code.length+1)+((22+t1+code.length+1)+((27+t2+code.length+1)+10+1)+1)+1,
    Eval.letE c0 (Eval.letE c1 (Eval.letE c2 returned)),?_⟩
  unfold gainB1ChildrenFee20
  dsimp only [code] at *
  omega

theorem gain_b1_children_polynomial20 {n : Nat} (s : Flat19 n) (hl : s.domains.length≤3*n) :
    gainB1ChildrenFee20 s≤10^30*(n+10)^14 := by
  have child:=gain_child_polynomial20 s hl
  have len : gainB1Program20.length=114:=rfl
  have expanded : gainB1ChildrenFee20 s≤3*(10^20*(n+10)^12)+3*114+100 := by
    unfold gainB1ChildrenFee20
    rw [len]
    omega
  apply expanded.trans
  ring_nf
  omega

theorem gain_b1_physical_coverage20 {n : Nat} (s : Flat19 n) (v : Fin n) (f : Coloring n) :
    Models (decode19 s) f ↔ ∃J∈gainB1Children20 s v,Models (decode19 J) f := by
  rw [Phase18.b1ChildrenGain_coverage18 (decode19 s) v f]
  rw [←gain_b1_children_source20 s v]
  constructor
  · rintro ⟨J,member,model⟩
    obtain ⟨T,hT,rfl⟩:=List.mem_map.mp member
    exact ⟨T,hT,model⟩
  · rintro ⟨T,hT,model⟩
    exact ⟨decode19 T,List.mem_map.mpr ⟨T,hT,rfl⟩,model⟩

theorem gain_b1_physical_progress20 {n : Nat} (s : Flat19 n) (v : Fin n) (D : Nat)
    (found : Phase18.findB1Gain18 (decode19 s) D=some v)
    (J : Flat19 n) (member : J∈gainB1Children20 s v) (survives : rejected (decode19 J)=false) :
    (ternarySet (decode19 J)).card+D≤(ternarySet (decode19 s)).card := by
  obtain ⟨c,_,eq⟩:=List.mem_map.mp member
  subst J
  rw [child_source19] at survives ⊢
  exact Phase18.b1Gain_progress18 _ v c D (Phase18.findB1Gain_sound18 _ D v found) survives

end SmallDiameterColoring.D3C65.Gain.Physical20
