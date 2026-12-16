import SmallDiameterColoring.C65GainServedCount20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gainChooseColorFee20 {n : Nat} (s : Flat19 n) (count : Nat) : Nat :=
  (gainChooseProgram20.length+1)*gainB1ChildrenFee20 s+3*gainServedCountFee20 n count+
    3*Arithmetic.scalarCeiling (n+3)+5*gainChooseProgram20.length+300

theorem gain_choose_color_execution20 {n : Nat} (s : Flat19 n) (v : Fin n) (targets : List (Fin n))
    (unique : targets.Nodup) (hl : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun gainChooseProgram20 [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val,natsVal (targets.map Fin.val)]
      gainChooseColorBody20 (.nat (Phase18.chooseColor (decode19 s) v targets.toFinset).val) (gainChooseColorFee20 s targets.length) := by
  let code:=gainChooseProgram20
  let J0:=(childC19 s v 0).1
  let J1:=(childC19 s v 1).1
  let J2:=(childC19 s v 2).1
  let a:=gainHitCount20 J0 targets
  let b:=gainHitCount20 J1 targets
  let c:=gainHitCount20 J2 targets
  let children:=listVal [flatValue20 J0,flatValue20 J1,flatValue20 J2]
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val,natsVal (targets.map Fin.val)]
  let env1:=children::env0
  let env2:=Value.nat a::env1
  let env3:=Value.nat b::env2
  let env4:=Value.nat c::env3
  have hlen:=gain_targets_length20 targets unique
  have childLen (color : Color) : (childC19 s v color).1.domains.length≤3*n :=
    (gain_child_shape20 s v color).1.length_le.trans hl
  obtain ⟨tj,generated,jCost⟩:=gain_b1_children_execution20 s v hl ht bound
  have preserve : PreservesLookup20 gainB1Program20 code := by
    intro label body found
    exact append_preserves_lookup20 gainOtherChildrenProgram20 gainChooseExtra20 label body
      (append_preserves_lookup20 gainB1Program20 gainOtherChildrenExtra20 label body found)
  obtain ⟨tu,childrenRun,uCost⟩:=eval_transport20 preserve generated
  have colors : List.finRange 3=[0,1,2] := by decide
  have repr : listVal ((gainB1Children20 s v).map flatValue20)=children := by
    simp only [gainB1Children20,colors,List.map_cons,List.map_nil,children,J0,J1,J2]
  rw [repr] at childrenRun
  have jArgs : Evals code env0 [.var 0,.var 1,.var 2,.var 3]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val] 15 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))
  have jCall:=Eval.call jArgs (show lookup code 9649=some gainB1ChildrenBody20 from rfl) childrenRun
  obtain ⟨t0,score0,zCost⟩:=gain_served_count_execution20 J0 (childLen 0) targets hlen
  obtain ⟨t1,score1,oCost⟩:=gain_served_count_execution20 J1 (childLen 1) targets hlen
  obtain ⟨t2,score2,tCost⟩:=gain_served_count_execution20 J2 (childLen 2) targets hlen
  have a0 : Evals code env1 [.var 1,.fst (.fst (.var 0)),.var 5]
      [.nat n,stateVal J0.domains,natsVal (targets.map Fin.val)] 15 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.fst (Eval.var rfl))) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have a1 : Evals code env2 [.var 2,.fst (.fst (.snd (.var 1))),.var 6]
      [.nat n,stateVal J1.domains,natsVal (targets.map Fin.val)] 19 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.fst (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have a2 : Evals code env3 [.var 3,.fst (.fst (.snd (.snd (.var 2)))),.var 7]
      [.nat n,stateVal J2.domains,natsVal (targets.map Fin.val)] 23 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have c0:=Eval.call a0 (show lookup code 9655=some gainServedCountBody20 from rfl) score0
  have c1:=Eval.call a1 (show lookup code 9655=some gainServedCountBody20 from rfl) score1
  have c2:=Eval.call a2 (show lookup code 9655=some gainServedCountBody20 from rfl) score2
  have scoreBound (J : Flat19 n) : gainHitCount20 J targets≤n := (List.length_filter_le _ _).trans hlen
  obtain ⟨tb,best,bCost⟩:=best_checks_execution15 code n a b c (scoreBound J0) (scoreBound J1) (scoreBound J2) .nil .nil 0
  have bArgs : Evals code env4 [.var 0,.var 1,.var 2,.nil,.nil,.lit 0,.var 4]
      [.nat c,.nat b,.nat a,.nil,.nil,.nat 0,.nat n] 22 := by
    simpa only [Nat.size_zero] using Evals.cons (Eval.var (p:=code) (env:=env4) (i:=0) rfl)
      (Evals.cons (Eval.var (p:=code) (env:=env4) (i:=1) rfl)
      (Evals.cons (Eval.var (p:=code) (env:=env4) (i:=2) rfl)
      (Evals.cons (Eval.nil env4) (Evals.cons (Eval.nil env4) (Evals.cons (Eval.lit env4 0)
        (Evals.cons (Eval.var (p:=code) (env:=env4) (i:=4) rfl) (Evals.nil _)))))))
  have bCall:=Eval.call bArgs (show lookup code 9656=some bestChecks15 from rfl) best
  have source : (Phase18.chooseColor (decode19 s) v targets.toFinset).val=
      (if b≤a ∧ c≤a then 0 else if c≤b then 1 else 2) := by
    unfold Phase18.chooseColor
    rw [←gain_hit_count_source20 s v 0 targets unique,←gain_hit_count_source20 s v 1 targets unique,
      ←gain_hit_count_source20 s v 2 targets unique]
    change (if b≤a ∧ c≤a then (0:Color) else if c≤b then 1 else 2).val=_
    split_ifs <;> rfl
  have paid:=uCost.trans (Nat.mul_le_mul_left (code.length+1) jCost)
  refine ⟨(15+tu+code.length+1)+((15+t0+code.length+1)+((19+t1+code.length+1)+
    ((23+t2+code.length+1)+(22+tb+code.length+1)+1)+1)+1)+1,?_,?_⟩
  · rw [source]
    exact Eval.letE jCall (Eval.letE c0 (Eval.letE c1 (Eval.letE c2 bCall)))
  · unfold gainChooseColorFee20
    dsimp only [code] at *
    omega

theorem gain_choose_color_polynomial20 {n : Nat} (s : Flat19 n) (targets : List (Fin n))
    (unique : targets.Nodup) (hl : s.domains.length≤3*n) :
    gainChooseColorFee20 s targets.length≤10^45*(n+10)^20 := by
  have child:=gain_b1_children_polynomial20 s hl
  have count:=gain_served_count_polynomial20 n targets.length (gain_targets_length20 targets unique)
  have len : gainChooseProgram20.length=122:=rfl
  have expanded : gainChooseColorFee20 s targets.length≤123*(10^30*(n+10)^14)+3*(10^30*(n+10)^14)+
      3*Arithmetic.scalarCeiling (n+3)+5*122+300 := by
    unfold gainChooseColorFee20
    rw [len]
    gcongr
  apply expanded.trans
  unfold Arithmetic.scalarCeiling
  ring_nf
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
