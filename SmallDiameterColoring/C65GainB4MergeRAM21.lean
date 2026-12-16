import SmallDiameterColoring.C65GainB4Source21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Solver18 Control21 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def b4MergeFee21 (n : Nat) : Nat :=
  (b4Program21.length+1)*10^80*(n+10)^32+2*Arithmetic.scalarCeiling (n+3)+b4Program21.length+200

theorem b4_merge_trial_execution21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun b4Program21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]
      b4MergeTrialBody21 (listVal (flatMergeTrialValues21 s x y h)) (b4MergeFee21 n) := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ k =>
    let P:=b4Program21
    let env0:=[Value.nat (k+1),stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]
    have eqBound:scalarCost .eq x.val y.val≤Arithmetic.scalarCeiling (k+1+3) := by
      apply Arithmetic.scalarCost_bound .eq _ _ (k+6)
      · have:=x.isLt;omega
      · have:=y.isLt;omega
      · simp only [evalOp];split <;> omega
    have eqRun:Eval P env0 (.bin .eq (.var 3) (.var 4)) (.nat (evalOp .eq x.val y.val))
        (9+scalarCost .eq x.val y.val) := Eval.bin .eq (Eval.var rfl) (Eval.var rfl)
    by_cases ne:x≠y
    · let J:=(mergeC19 s x y ne (paletteWords21 h)).1
      let env1:=Value.nat k::env0
      let env2:=flatValue20 J::env1
      have neq:x.val≠y.val:=fun eq=>ne (Fin.ext eq)
      have test:Eval P env0 (.bin .eq (.var 3) (.var 4)) (.nat 0)
          (9+scalarCost .eq x.val y.val) := by simpa only [evalOp,if_neg neq] using eqRun
      have subBound:scalarCost .sub (k+1) 1≤Arithmetic.scalarCeiling (k+1+3) := by
        apply Arithmetic.scalarCost_bound .sub _ _ (k+6) <;> (try simp only [evalOp]) <;> omega
      have subtract:Eval P env0 (.bin .sub (.var 0) (.lit 1)) (.nat k)
          (3+scalarCost .sub (k+1) 1) := by
        simpa only [Nat.size_one,evalOp,Nat.add_sub_cancel] using
          Eval.bin .sub (Eval.var (p:=P) (env:=env0) (i:=0) rfl) (Eval.lit env0 1)
      obtain ⟨tm,em,pm⟩:=merge_physical_execution20 s x y ne (paletteWords21 h) hl ht bound
      rw [palette_triple_source20] at em
      obtain ⟨tu,eu,pu⟩:=eval_transport20 b4_preserves_merge21 em
      have args:Evals P env1 [.var 0,.var 4,.var 5,.var 6,.var 2,.var 3]
          [.nat k,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h),stateVal s.domains,pairsVal s.tables] 33 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1))))))
      have merge:=Eval.call args (show lookup P 9642=some mergeBody20 from rfl) eu
      have returned:Eval P env2
          (.pair (.pair (exprList [.var 1,.fst (.var 0),.snd (.var 0)])
            (exprList [.lit 1,.var 5,.var 6,.var 2,.var 7])) .nil)
          (listVal [flatMergeBranchValue21 s x y ne h]) 45 := by
        simpa only [flatMergeBranchValue21,physicalProblemVal21,flatValue20,exprList,listVal,
          List.foldr_cons,List.foldr_nil,Nat.size_one,env2,env1,env0,J] using
          Eval.pair (Eval.pair
            (Eval.pair (Eval.var (p:=P) (env:=env2) (i:=1) rfl)
              (Eval.pair (Eval.fst (Eval.var (p:=P) (env:=env2) (i:=0) rfl))
                (Eval.pair (Eval.snd (Eval.var (p:=P) (env:=env2) (i:=0) rfl)) (Eval.nil env2))))
            (Eval.pair (Eval.lit env2 1) (Eval.pair (Eval.var (p:=P) (env:=env2) (i:=5) rfl)
              (Eval.pair (Eval.var (p:=P) (env:=env2) (i:=6) rfl)
                (Eval.pair (Eval.var (p:=P) (env:=env2) (i:=2) rfl)
                  (Eval.pair (Eval.var (p:=P) (env:=env2) (i:=7) rfl) (Eval.nil env2))))))) (Eval.nil env2)
      have run:=Eval.ite_zero (yes:=.nil) test (Eval.letE subtract (Eval.letE merge returned))
      have poly:=merge_physical_polynomial20 s x y ne (paletteWords21 h) hl ht
      have total:=pu.trans (Nat.mul_le_mul_left (P.length+1) (pm.trans poly))
      rw [←Nat.mul_assoc] at total
      refine ⟨(9+scalarCost .eq x.val y.val)+((3+scalarCost .sub (k+1) 1)+
        ((33+tu+P.length+1)+45+1)+1)+1,?_,?_⟩
      · simpa only [b4MergeTrialBody21,flatMergeTrialValues21,dif_pos ne,env0,env1,env2,J] using run
      · unfold b4MergeFee21
        rw [show k+1+10=k+11 by omega]
        dsimp only [P] at *
        omega
    · have same:x=y:=not_ne_iff.mp ne
      subst y
      have test:Eval P env0 (.bin .eq (.var 3) (.var 4)) (.nat 1)
          (9+scalarCost .eq x.val x.val) := by simpa only [evalOp,ite_true] using eqRun
      have run:=Eval.ite_pos
        (no:=.letE (.bin .sub (.var 0) (.lit 1))
          (.letE (.call 9642 [.var 0,.var 4,.var 5,.var 6,.var 2,.var 3])
            (.pair (.pair (exprList [.var 1,.fst (.var 0),.snd (.var 0)])
              (exprList [.lit 1,.var 5,.var 6,.var 2,.var 7])) .nil)))
        (by decide : (1:Nat)≠0) test (Eval.nil env0)
      refine ⟨9+scalarCost .eq x.val x.val+1+1+1,?_,?_⟩
      · simpa only [b4MergeTrialBody21,flatMergeTrialValues21,dif_neg (not_ne_iff.mpr rfl),
          listVal,Nat.size_one,env0] using run
      · unfold b4MergeFee21
        dsimp only [P] at *
        omega

end SmallDiameterColoring.D3C65.Gain.Physical21
