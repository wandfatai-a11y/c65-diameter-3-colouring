import SmallDiameterColoring.C65GainPathTargetCosts21
import SmallDiameterColoring.C65GainControlData21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Control21 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def flatSameBranchVal21 {n : Nat} (J : Flat19 n) : Value :=
  .pair (listVal [.nat n,stateVal J.domains,pairsVal J.tables]) (listVal [.nat 0])
def packSameBranchBody21 : Expr := .pair (exprList [.var 1,.fst (.var 0),.snd (.var 0)]) (exprList [.lit 0])
def mapSameBranchesBody21 : Expr := mapLoopBody 14001 14000
def b1PreliminaryBody21 : Expr := .letE (.call 9649 [.var 0,.var 1,.var 2,.var 3]) (.call 14001 [.var 0,.var 1])
def pathPreliminaryBody21 : Expr := .letE (.call 11005 [.var 0,.var 1,.var 2,.var 3])
  (.letE (.call 9657 [.var 1,.var 2,.var 3,.var 4,.var 0])
    (.letE (.call 9651 [.var 2,.var 3,.var 4,.var 5,.var 0])
      (.letE (.call 9648 [.var 3,.var 4,.var 5,.var 6,.var 1])
        (.call 14001 [.pair (.var 1) (.pair (.var 0) .nil),.var 4]))))
def preliminaryEntries21 : Program := [(14000,packSameBranchBody21),(14001,mapSameBranchesBody21),
  (14002,b1PreliminaryBody21),(14003,pathPreliminaryBody21)]
def preliminaryProgram21 : Program := pathTargetsProgram21++preliminaryEntries21

theorem pack_same_branch_execution21 {n : Nat} (p : Program) (J : Flat19 n) :
    Eval p [flatValue20 J,.nat n] packSameBranchBody21 (flatSameBranchVal21 J) 14 := by
  simpa only [packSameBranchBody21,flatSameBranchVal21,exprList,listVal,List.foldr_cons,List.foldr_nil,Nat.size_zero]
    using Eval.pair (Eval.pair (Eval.var (p:=p) (env:=[flatValue20 J,Value.nat n]) (i:=1) rfl)
      (Eval.pair (Eval.fst (Eval.var (p:=p) (env:=[flatValue20 J,Value.nat n]) (i:=0) rfl))
        (Eval.pair (Eval.snd (Eval.var (p:=p) (env:=[flatValue20 J,Value.nat n]) (i:=0) rfl)) (Eval.nil _))))
      (Eval.pair (Eval.lit (p:=p) [flatValue20 J,Value.nat n] 0) (Eval.nil _))

def mapSameBranchesFee21 (p : Program) (k : Nat) : Nat := loopFactor p 14*(4*k+1)

theorem map_same_branches_execution21 {n : Nat} (p : Program)
    (h0:lookup p 14000=some packSameBranchBody21) (h1:lookup p 14001=some mapSameBranchesBody21)
    (xs : List (Flat19 n)) :
    BoundedRun p [listVal (xs.map flatValue20),.nat n] mapSameBranchesBody21
      (listVal (xs.map flatSameBranchVal21)) (mapSameBranchesFee21 p xs.length) := by
  let f:=fun J : Flat19 n => (J,1)
  obtain ⟨t,ev,paid⟩:=map_loop_execution p 14001 14000 packSameBranchBody21 h1 h0 flatValue20 flatSameBranchVal21 f xs (.nat n) 14
    (fun J _ => ⟨14,pack_same_branch_execution21 p J,le_rfl⟩)
  have count:=Costed.mapM_bound f xs 1 (by intro J hJ;rfl)
  refine ⟨t,?_,?_⟩
  · simpa only [mapSameBranchesBody21,Costed.mapM_value,f,List.map_map,Function.comp_def] using ev
  · exact paid.trans (Nat.mul_le_mul_left _ (by omega : (Costed.mapM f xs).2≤4*xs.length+1))

theorem preliminary_preserves_b1_21 : PreservesLookup20 gainB1Program20 preliminaryProgram21 := by
  intro label body found
  have a:=append_preserves_lookup20 gainB1Program20 gainOtherChildrenExtra20 label body found
  have b:=append_preserves_lookup20 gainOtherChildrenProgram20 gainChooseExtra20 label body a
  have c:=append_preserves_lookup20 gainChooseProgram20 (dest3Program20++pathTargetsEntries21++preliminaryEntries21) label body b
  simpa only [preliminaryProgram21,pathTargetsProgram21,List.append_assoc] using c

def b1PreliminaryFee21 {n : Nat} (s : Flat19 n) : Nat :=
  (preliminaryProgram21.length+1)*gainB1ChildrenFee20 s+mapSameBranchesFee21 preliminaryProgram21 3+2*preliminaryProgram21.length+100

theorem b1_preliminary_execution21 {n : Nat} (s : Flat19 n) (v : Fin n)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun preliminaryProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val] b1PreliminaryBody21
      (listVal ((gainB1Children20 s v).map flatSameBranchVal21)) (b1PreliminaryFee21 s) := by
  let p:=preliminaryProgram21;let env:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val]
  let xs:=gainB1Children20 s v;let env1:=listVal (xs.map flatValue20)::env
  obtain ⟨t,ev,paid⟩:=gain_b1_children_execution20 s v hl ht bound
  obtain ⟨tu,lifted,uCost⟩:=eval_transport20 preliminary_preserves_b1_21 ev
  have args:Evals p env [.var 0,.var 1,.var 2,.var 3] [.nat n,stateVal s.domains,pairsVal s.tables,.nat v.val] 15 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env))))
  have call:=Eval.call args (show lookup p 9649=some gainB1ChildrenBody20 from rfl) lifted
  obtain ⟨tm,mapped,mCost⟩:=map_same_branches_execution21 p rfl rfl xs
  have ma:Evals p env1 [.var 0,.var 1] [listVal (xs.map flatValue20),.nat n] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1))
  have mc:=Eval.call ma (show lookup p 14001=some mapSameBranchesBody21 from rfl) mapped
  have length:xs.length=3 := by simp only [xs,gainB1Children20,List.length_map,List.length_finRange]
  rw [length] at mCost
  have total:=uCost.trans (Nat.mul_le_mul_left (p.length+1) paid)
  refine ⟨(15+tu+p.length+1)+(6+tm+p.length+1)+1,Eval.letE call mc,?_⟩
  unfold b1PreliminaryFee21;dsimp only [p] at *;omega

theorem b1_preliminary_native_source21 {n : Nat} (s : Flat19 n) (v : Fin n) :
    (gainB1Children20 s v).map (fun J => NativeBranch21.same ⟨n,decode19 s⟩ (decode19 J))=
      nativePreliminary21 ⟨n,decode19 s⟩ (.b1 v) := by
  simpa only [nativePreliminary21,List.map_map,Function.comp_def] using
    congrArg (List.map (NativeBranch21.same ⟨n,decode19 s⟩)) (gain_b1_children_source20 s v)

end SmallDiameterColoring.D3C65.Gain.Physical21
