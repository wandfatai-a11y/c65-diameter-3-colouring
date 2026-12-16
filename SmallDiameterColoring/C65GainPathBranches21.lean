import SmallDiameterColoring.C65GainPreliminaryBranches21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Control21 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def pathColor21 {n : Nat} (s : Flat19 n) (v : Fin n) : Color :=
  chooseColor (decode19 s) v (pathTargetsList21 s v).toFinset
def pathChildren21 {n : Nat} (s : Flat19 n) (v : Fin n) : List (Flat19 n) :=
  [(shortChildC19 s v (pathColor21 s v)).1,(childC19 s v (pathColor21 s v)).1]

theorem preliminary_preserves_choose21 : PreservesLookup20 gainChooseProgram20 preliminaryProgram21 := by
  intro label body found
  have lifted:=append_preserves_lookup20 gainChooseProgram20 (dest3Program20++pathTargetsEntries21++preliminaryEntries21) label body found
  simpa only [preliminaryProgram21,pathTargetsProgram21,List.append_assoc] using lifted

theorem preliminary_preserves_other21 : PreservesLookup20 gainOtherChildrenProgram20 preliminaryProgram21 := by
  intro label body found
  exact preliminary_preserves_choose21 label body
    (append_preserves_lookup20 gainOtherChildrenProgram20 gainChooseExtra20 label body found)

def pathPreliminaryFee21 {n : Nat} (s : Flat19 n) (v : Fin n) : Nat :=
  (preliminaryProgram21.length+1)*(gainPathTargetsFee21 s+gainChooseColorFee20 s (pathTargetsList21 s v).length+
    gainShortChildFee20 s+gainChildFee20 s)+mapSameBranchesFee21 preliminaryProgram21 2+5*preliminaryProgram21.length+300

theorem path_preliminary_execution21 {n : Nat} (s : Flat19 n) (v : Fin n)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun preliminaryProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val] pathPreliminaryBody21
      (listVal ((pathChildren21 s v).map flatSameBranchVal21)) (pathPreliminaryFee21 s v) := by
  let p:=preliminaryProgram21
  let targets:=pathTargetsList21 s v
  let c:=pathColor21 s v
  let J0:=(shortChildC19 s v c).1;let J1:=(childC19 s v c).1
  let env:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val]
  let env1:=natsVal (targets.map Fin.val)::env
  let env2:=Value.nat c.val::env1
  let env3:=flatValue20 J0::env2
  let env4:=flatValue20 J1::env3
  obtain ⟨t0,e0,b0⟩:=gain_path_targets_execution21 s v hl ht bound
  obtain ⟨u0,f0,c0⟩:=eval_append20 preliminaryEntries21 e0
  have a0:Evals p env [.var 0,.var 1,.var 2,.var 3] [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val] 15 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env))))
  have call0:=Eval.call a0 (show lookup p 11005=some pathTargetsGainBody21 from rfl) f0
  obtain ⟨t1,e1,b1⟩:=gain_choose_color_execution20 s v targets (path_targets_nodup21 s v) hl ht bound
  obtain ⟨u1,f1,c1⟩:=eval_transport20 preliminary_preserves_choose21 e1
  have a1:Evals p env1 [.var 1,.var 2,.var 3,.var 4,.var 0]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val,natsVal (targets.map Fin.val)] 21 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1)))))
  have call1:=Eval.call a1 (show lookup p 9657=some gainChooseColorBody20 from rfl) f1
  obtain ⟨t2,e2,b2⟩:=gain_short_child_execution20 s v c hl ht bound
  obtain ⟨u2,f2,c2⟩:=eval_transport20 preliminary_preserves_other21 e2
  have a2:Evals p env2 [.var 2,.var 3,.var 4,.var 5,.var 0]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val,.nat c.val] 25 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env2)))))
  have call2:=Eval.call a2 (show lookup p 9651=some gainShortChildBody20 from rfl) f2
  obtain ⟨t3,e3,b3⟩:=gain_child_execution20 s v c hl ht bound
  obtain ⟨u3,f3,c3⟩:=eval_transport20 preliminary_preserves_b1_21 e3
  have a3:Evals p env3 [.var 3,.var 4,.var 5,.var 6,.var 1]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val,.nat c.val] 30 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env3)))))
  have call3:=Eval.call a3 (show lookup p 9648=some gainChildBody20 from rfl) f3
  obtain ⟨tm,em,bm⟩:=map_same_branches_execution21 p rfl rfl [J0,J1]
  have am:Evals p env4 [.pair (.var 1) (.pair (.var 0) .nil),.var 4]
      [listVal ([J0,J1].map flatValue20),.nat n] 14 :=
    Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env4)))
      (Evals.cons (Eval.var rfl) (Evals.nil env4))
  have callm:=Eval.call am (show lookup p 14001=some mapSameBranchesBody21 from rfl) em
  have p0:=c0.trans (Nat.mul_le_mul_left (p.length+1) b0)
  have p1:=c1.trans (Nat.mul_le_mul_left (p.length+1) b1)
  have p2:=c2.trans (Nat.mul_le_mul_left (p.length+1) b2)
  have p3:=c3.trans (Nat.mul_le_mul_left (p.length+1) b3)
  refine ⟨(15+u0+p.length+1)+((21+u1+p.length+1)+((25+u2+p.length+1)+
      ((30+u3+p.length+1)+(14+tm+p.length+1)+1)+1)+1)+1,?_,?_⟩
  · simpa only [pathPreliminaryBody21,pathChildren21,targets,c,J0,J1,pathColor21]
      using Eval.letE call0 (Eval.letE call1 (Eval.letE call2 (Eval.letE call3 callm)))
  · simp only [List.length_cons,List.length_nil] at bm
    unfold pathPreliminaryFee21
    dsimp only [p,targets] at *
    nlinarith

theorem path_preliminary_native_source21 {n : Nat} (s : Flat19 n) (v : Fin n) :
    (pathChildren21 s v).map (fun J => NativeBranch21.same ⟨n,decode19 s⟩ (decode19 J))=
      nativePreliminary21 ⟨n,decode19 s⟩ (.path v) := by
  simp only [pathChildren21,pathColor21,path_targets_source21,shortChild_source19,child_source19,
    nativePreliminary21,List.map_cons,List.map_nil]

end SmallDiameterColoring.D3C65.Gain.Physical21
