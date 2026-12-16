import SmallDiameterColoring.C65GainShadow20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def shadowHeadBody20 : Expr :=
  .ite (.bin .eq (.snd (.fst (.var 1))) (.lit 0))
    (.ite (.bin .eq (.snd (.snd (.var 1))) (.lit 0))
      (.call 9603 [.fst (.fst (.var 1)),.fst (.snd (.var 1)),.var 0]) (.lit 0)) (.lit 0)

def shadowScanBody20 : Expr :=
  .ite (.isnil (.var 1)) .nil
    (.letE (.call 9604 [.var 0,.fst (.var 1)])
      (.letE (.call 9605 [.var 1,.snd (.var 2)])
        (.ite (.var 1)
          (.pair (.pair (.fst (.fst (.fst (.var 3)))) (.fst (.snd (.fst (.var 3))))) (.var 0)) (.var 0))))

def shadowBody20 : Expr :=
  .letE (.call 9007 [.var 0]) (.call 9605 [.var 2,.var 0])

def shadowExtra20 : Program := [(9604,shadowHeadBody20),(9605,shadowScanBody20),(9606,shadowBody20)]
def shadowProgram20 : Program := supportProgram20++shadowExtra20

theorem shadow_head_execution20 {n : Nat} (s : Flat19 n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (m : ClosureMove n) :
    BoundedRun shadowProgram20 [pairsVal s.tables,quadVal19 m] shadowHeadBody20
      (boolVal (shadowHead20 s m)) (3000000000*(n+3)^3*(s.tables.length+1)) := by
  let p:=shadowProgram20
  let env:=[pairsVal s.tables,quadVal19 m]
  obtain ⟨ta,adj,aCost⟩:=strong_adjacency_execution20 s bound m.1 m.2.2.1
  obtain ⟨tb,transported,tCost⟩:=eval_append20 shadowExtra20 adj
  have plen : p.length=24:=rfl
  have aPaid : tb≤25*(100001000*(n+3)^3*(s.tables.length+1)) :=
    tCost.trans (by simpa only [show (supportProgram20++shadowExtra20).length+1=25 from rfl] using Nat.mul_le_mul_left 25 aCost)
  have args : Evals p env [.fst (.fst (.var 1)),.fst (.snd (.var 1)),.var 0]
      [.nat m.1.val,.nat m.2.2.1.val,pairsVal s.tables] 13 :=
    Evals.cons (Eval.fst (Eval.fst (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have callAdj:=Eval.call args (show lookup p 9603=some adjacencyBody20 from rfl) transported
  have qa : Eval p env (.bin .eq (.snd (.fst (.var 1))) (.lit 0)) (.nat (evalOp .eq m.2.1.val 0))
      (5+scalarCost .eq m.2.1.val 0) := by
    simpa only [Nat.size_zero] using Eval.bin .eq (Eval.snd (Eval.fst (Eval.var (p:=p) (env:=env) (i:=1) rfl))) (Eval.lit env 0)
  have qb : Eval p env (.bin .eq (.snd (.snd (.var 1))) (.lit 0)) (.nat (evalOp .eq m.2.2.2.val 0))
      (5+scalarCost .eq m.2.2.2.val 0) := by
    simpa only [Nat.size_zero] using Eval.bin .eq (Eval.snd (Eval.snd (Eval.var (p:=p) (env:=env) (i:=1) rfl))) (Eval.lit env 0)
  have all : ∃t,Eval p env shadowHeadBody20 (boolVal (shadowHead20 s m)) t ∧
      t≤tb+scalarCost .eq m.2.1.val 0+scalarCost .eq m.2.2.2.val 0+60 := by
    by_cases ha:m.2.1=0
    · have ea : m.2.1.val=0:=congrArg Fin.val ha
      have ca : Eval p env (.bin .eq (.snd (.fst (.var 1))) (.lit 0)) (.nat 1) (5+scalarCost .eq m.2.1.val 0) := by simpa only [evalOp,ea,ite_true] using qa
      by_cases hb:m.2.2.2=0
      · have eb : m.2.2.2.val=0:=congrArg Fin.val hb
        have cb : Eval p env (.bin .eq (.snd (.snd (.var 1))) (.lit 0)) (.nat 1) (5+scalarCost .eq m.2.2.2.val 0) := by simpa only [evalOp,eb,ite_true] using qb
        have run:=Eval.ite_pos (no:=.lit 0) (by decide : (1:Nat)≠0) ca
          (Eval.ite_pos (no:=.lit 0) (by decide : (1:Nat)≠0) cb callAdj)
        refine ⟨(5+scalarCost .eq m.2.1.val 0)+((5+scalarCost .eq m.2.2.2.val 0)+(13+tb+p.length+1)+Nat.size 1+1)+Nat.size 1+1,?_,?_⟩
        · simpa only [shadowHeadBody20,shadowHead20,ha,hb,decide_true,Bool.true_and] using run
        · norm_num only [Nat.size_one];rw [plen];omega
      · have eb : m.2.2.2.val≠0:=fun eq=>hb (Fin.ext eq)
        have cb : Eval p env (.bin .eq (.snd (.snd (.var 1))) (.lit 0)) (.nat 0) (5+scalarCost .eq m.2.2.2.val 0) := by simpa only [evalOp,if_neg eb] using qb
        have run:=Eval.ite_pos (no:=.lit 0) (by decide : (1:Nat)≠0) ca
          (Eval.ite_zero (yes:=.call 9603 [.fst (.fst (.var 1)),.fst (.snd (.var 1)),.var 0]) cb (Eval.lit env 0))
        refine ⟨(5+scalarCost .eq m.2.1.val 0)+((5+scalarCost .eq m.2.2.2.val 0)+(Nat.size 0+1)+1)+Nat.size 1+1,?_,?_⟩
        · simpa only [shadowHeadBody20,shadowHead20,ha,decide_true,decide_eq_false hb,Bool.true_and,Bool.false_and,boolVal,ite_false] using run
        · norm_num only [Nat.size_one,Nat.size_zero];omega
    · have ea : m.2.1.val≠0:=fun eq=>ha (Fin.ext eq)
      have ca : Eval p env (.bin .eq (.snd (.fst (.var 1))) (.lit 0)) (.nat 0) (5+scalarCost .eq m.2.1.val 0) := by simpa only [evalOp,if_neg ea] using qa
      have run:=Eval.ite_zero (yes:=.ite (.bin .eq (.snd (.snd (.var 1))) (.lit 0))
        (.call 9603 [.fst (.fst (.var 1)),.fst (.snd (.var 1)),.var 0]) (.lit 0)) ca (Eval.lit env 0)
      refine ⟨(5+scalarCost .eq m.2.1.val 0)+(Nat.size 0+1)+1,?_,?_⟩
      · simpa only [shadowHeadBody20,shadowHead20,decide_eq_false ha,Bool.false_and,boolVal,ite_false] using run
      · norm_num only [Nat.size_zero];omega
  obtain ⟨t,run,cost⟩:=all
  refine ⟨t,run,?_⟩
  have a:=m.2.1.isLt;have b:=m.2.2.2.isLt
  have ca:=Arithmetic.scalarCost_bound .eq m.2.1.val 0 3 (by omega) (by omega) (by simp only [evalOp];split <;> omega)
  have cb:=Arithmetic.scalarCost_bound .eq m.2.2.2.val 0 3 (by omega) (by omega) (by simp only [evalOp];split <;> omega)
  norm_num only [Nat.reduceMul,Nat.reduceAdd,Nat.reducePow] at ca cb
  have unit : 1≤(n+3)^3*(s.tables.length+1) := by
    have pw : 1≤(n+3)^3:=Nat.one_le_pow _ _ (by omega)
    have mul:=Nat.mul_le_mul_right (s.tables.length+1) pw
    simp only [Nat.one_mul] at mul
    omega
  nlinarith

def shadowScanFee20 (n T : Nat) : Nat := 3000001000*(n+3)^3*(T+1)

theorem shadow_scan_execution20 {n : Nat} (s : Flat19 n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (ms : List (ClosureMove n)) :
    BoundedRun shadowProgram20 [pairsVal s.tables,quadListVal19 ms] shadowScanBody20
      (pairsVal ((shadowScan20 s ms).map indexPair)) ((ms.length+1)*shadowScanFee20 n s.tables.length) := by
  let p:=shadowProgram20
  have plen : p.length=24:=rfl
  induction ms with
  | nil =>
    refine ⟨6,?_,?_⟩
    · simpa only [shadowScanBody20,shadowScan20,List.map_nil,Nat.size_one] using
        (Eval.ite_pos (no:=Expr.letE (.call 9604 [.var 0,.fst (.var 1)])
          (.letE (.call 9605 [.var 1,.snd (.var 2)])
          (.ite (.var 1) (.pair (.pair (.fst (.fst (.fst (.var 3)))) (.fst (.snd (.fst (.var 3))))) (.var 0)) (.var 0))))
          (by decide : (1:Nat)≠0)
          (Eval.isnil_nil (Eval.var (p:=p) (env:=[pairsVal s.tables,quadListVal19 ([]:List (ClosureMove n))]) (i:=1) rfl)) (Eval.nil _))
    · have unit : 1≤(n+3)^3*(s.tables.length+1) := by
        have pw : 1≤(n+3)^3:=Nat.one_le_pow _ _ (by omega)
        have mul:=Nat.mul_le_mul_right (s.tables.length+1) pw
        simp only [Nat.one_mul] at mul
        omega
      dsimp only [List.length_nil,shadowScanFee20]
      nlinarith
  | cons m ms ih =>
    obtain ⟨th,head,hCost⟩:=shadow_head_execution20 s bound m
    obtain ⟨tr,rec,rCost⟩:=ih
    let env0:=[pairsVal s.tables,quadListVal19 (m::ms)]
    let env1:=boolVal (shadowHead20 s m)::env0
    let env2:=pairsVal ((shadowScan20 s ms).map indexPair)::env1
    have headArgs : Evals p env0 [.var 0,.fst (.var 1)] [pairsVal s.tables,quadVal19 m] 7 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
    have callHead:=Eval.call headArgs (show lookup p 9604=some shadowHeadBody20 from rfl) head
    have recArgs : Evals p env1 [.var 1,.snd (.var 2)] [pairsVal s.tables,quadListVal19 ms] 9 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
    have callRec:=Eval.call recArgs (show lookup p 9605=some shadowScanBody20 from rfl) rec
    have post : ∃t,Eval p env2
        (.ite (.var 1) (.pair (.pair (.fst (.fst (.fst (.var 3)))) (.fst (.snd (.fst (.var 3))))) (.var 0)) (.var 0))
        (pairsVal ((shadowScan20 s (m::ms)).map indexPair)) t ∧ t≤21 := by
      have cond : Eval p env2 (.var 1) (boolVal (shadowHead20 s m)) 2 := Eval.var rfl
      cases h:shadowHead20 s m with
      | false =>
        have test : Eval p env2 (.var 1) (.nat 0) 2:=by simpa only [h,boolVal] using cond
        refine ⟨4,?_,by omega⟩
        simpa only [shadowScan20,h,Bool.false_eq_true,↓reduceIte] using
          (Eval.ite_zero (yes:=.pair (.pair (.fst (.fst (.fst (.var 3)))) (.fst (.snd (.fst (.var 3))))) (.var 0)) test (Eval.var (p:=p) (env:=env2) (i:=0) rfl))
      | true =>
        have test : Eval p env2 (.var 1) (.nat 1) 2:=by simpa only [h,boolVal] using cond
        have returned : Eval p env2
            (.pair (.pair (.fst (.fst (.fst (.var 3)))) (.fst (.snd (.fst (.var 3))))) (.var 0))
            (pairsVal (((m.1,m.2.2.1)::shadowScan20 s ms).map indexPair)) 17 :=
          Eval.pair (Eval.pair (Eval.fst (Eval.fst (Eval.fst (Eval.var rfl))))
            (Eval.fst (Eval.snd (Eval.fst (Eval.var rfl))))) (Eval.var rfl)
        refine ⟨21,?_,le_rfl⟩
        simpa only [shadowScan20,h,↓reduceIte,Nat.size_one] using
          (Eval.ite_pos (no:=.var 0) (by decide : (1:Nat)≠0) test returned)
    obtain ⟨tp,post,postCost⟩:=post
    have test : Eval p env0 (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    have run:=Eval.ite_zero (yes:=.nil) test (Eval.letE callHead (Eval.letE callRec post))
    refine ⟨3+((7+th+p.length+1)+(9+tr+p.length+1+tp+1)+1)+1,?_,?_⟩
    · simpa only [shadowScanBody20] using run
    · simp only [List.length_cons]
      have one : 1≤(n+3)^3 := Nat.one_le_pow _ _ (by omega)
      have slack : 2*p.length+45≤1000*(n+3)^3*(s.tables.length+1) := by rw [plen];nlinarith
      unfold shadowScanFee20 at rCost ⊢
      nlinarith

-- Complete physical shadow construction from n and an explicit table list.
-- Canonical moves are generated by the preserved closed generator, with the
-- catalog-extension cost paid by eval_append20.
theorem shadow_construction_execution20 {n : Nat} (s : Flat19 n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (ht : s.tables.length≤9*n*n) :
    ∃ticks,Eval shadowProgram20 [.nat n,pairsVal s.tables] shadowBody20
      (edgesVal (shadowGraph20 s)) ticks ∧ ticks≤1000000000000000*(n+3)^8 := by
  let p:=shadowProgram20
  let env0:=[Value.nat n,pairsVal s.tables]
  let env1:=quadListVal19 (closureMoves n)::env0
  have generation:=candidates_execution19 n
  obtain ⟨tg,generated,gCost⟩:=eval_append20
    ([(9600,witnessBody20),(9601,findMatchingBody20),(9602,preferredBody20),(9603,adjacencyBody20)]++shadowExtra20) generation
  have codeEq : completeClosureProgram19++
      ([(9600,witnessBody20),(9601,findMatchingBody20),(9602,preferredBody20),(9603,adjacencyBody20)]++shadowExtra20)=p := by
    simp only [p,shadowProgram20,supportProgram20,List.append_assoc]
  rw [codeEq] at generated gCost
  obtain ⟨ts,scanned,sCost⟩:=shadow_scan_execution20 s bound (closureMoves n)
  have gArgs : Evals p env0 [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have callGen:=Eval.call gArgs (show lookup p 9007=some candidatesBody19 from rfl) generated
  have sArgs : Evals p env1 [.var 2,.var 0] [pairsVal s.tables,quadListVal19 (closureMoves n)] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have callScan:=Eval.call sArgs (show lookup p 9605=some shadowScanBody20 from rfl) scanned
  refine ⟨3+tg+p.length+1+(7+ts+p.length+1)+1,?_,?_⟩
  · simpa only [shadowBody20,edgesVal,shadowGraph20,shadowEdges20] using Eval.letE callGen callScan
  · have plen : p.length=24:=rfl
    have generationPaid:=Nat.mul_le_mul_left (p.length+1) (candidates_polynomial19 n)
    have genBound : tg≤25*(100000*(n+3)^5) := by rw [plen] at generationPaid gCost;exact gCost.trans generationPaid
    rw [closureMoves_length] at sCost
    have scanBound := sCost.trans (Nat.mul_le_mul_left (9*n*n+1)
      (Nat.mul_le_mul_left (3000001000*(n+3)^3) (Nat.add_le_add_right ht 1)))
    have finalBound : 25*(100000*(n+3)^5)+(9*n*n+1)*(3000001000*(n+3)^3*(9*n*n+1))+61≤1000000000000000*(n+3)^8 := by
      ring_nf
      omega
    unfold shadowScanFee20 at scanBound
    rw [plen]
    omega

end SmallDiameterColoring.D3C65.Gain.Physical20
