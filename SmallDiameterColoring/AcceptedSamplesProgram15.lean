import SmallDiameterColoring.SampleUnionProgram15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

def listify (f : α → Costed.Run (Option β)) (x : α) : Costed.Run (List β) := ((f x).1.toList,(f x).2)

theorem listify_value (f : α → Costed.Run (Option β)) (xs : List α) :
    (Costed.flatMapM (listify f) xs).1=(Costed.filterMapM f xs).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Costed.flatMapM,Costed.filterMapM,listify,(Exec.appendC_spec _ _).1,ih]
    cases (f x).1 <;> rfl

theorem listify_cost (f : α → Costed.Run (Option β)) (xs : List α) :
    (Costed.flatMapM (listify f) xs).2≤2*(Costed.filterMapM f xs).2 := by
  induction xs with
  | nil => simp [Costed.flatMapM,Costed.filterMapM]
  | cons x xs ih =>
    simp only [Costed.flatMapM,Costed.filterMapM,listify,(Exec.appendC_spec _ _).2]
    have hlen : (f x).1.toList.length≤1 := by cases (f x).1 <;> simp
    omega

def acceptedTest {n : Nat} (labels anchors : List (Fin n)) (p : Nat) (hp : 0<p)
    (left right limit : Nat) (seed : Sampling.Seed p × Sampling.Seed p) : Costed.Run (Option (List (Fin n))) :=
  let union := Sampling.sampleUnionPreparedC labels anchors p hp seed left right
  let size := Costed.lengthC union.1
  (if size.1≤limit then some union.1 else none,union.2+size.2+2)

def acceptedChoose : Expr := .ite (.bin .le (.var 0) (listField 3 5)) (.pair (.var 1) .nil) .nil
def acceptedAdapterBody : Expr :=
  .letE (.call 288 [contextField 0,contextField 1,contextField 2,.var 0,contextField 3,contextField 4,contextField 6])
    (.letE (.call 287 [.var 0]) acceptedChoose)
def acceptedLoopBody : Expr := flatLoopBody 290 289
def acceptedBody : Expr := .call 290 [.var 3,exprList [.var 0,.var 1,.var 2,.var 4,.var 5,.var 6,.var 7]]

def acceptedAdapterFactor (P : Program) (n labels p left right limit : Nat) :=
  sampleUnionFactor P n labels p left right+lengthFactor P n+thresholdCost n limit+2*P.length+100
def acceptedFactor (P : Program) (n labels p left right limit : Nat) :=
  2*loopFactor P (acceptedAdapterFactor P n labels p left right limit)+P.length+48

structure AcceptedCode (P : Program) extends SampleCode P : Prop where
  h289 : lookup P 289=some acceptedAdapterBody
  h290 : lookup P 290=some acceptedLoopBody
  h291 : lookup P 291=some acceptedBody

theorem le_threshold_cost_bound (x n limit : Nat) (hx : x≤n) : scalarCost .le x limit≤thresholdCost n limit := by
  have hs : x.size≤x := Nat.size_le.mpr (Nat.lt_two_pow_self (n := x))
  have hr : (evalOp .le x limit).size≤1 := by by_cases h : x≤limit <;> simp [evalOp,h]
  have ht : x.size+limit.size+(evalOp .le x limit).size+1≤n+limit.size+3 := by omega
  unfold scalarCost thresholdCost
  exact Nat.add_le_add_left (Nat.pow_le_pow_left ht 3) 1

theorem accepted_adapter_execution (P : Program) (code : SampleCode P)
    {n : Nat} (labels anchors : List (Fin n)) (p : Nat) (hp : 0<p)
    (left right limit : Nat) (seed : Sampling.Seed p × Sampling.Seed p) :
    BoundedRun P [doubleSeedVal seed,listVal [vertexListVal labels,vertexListVal anchors,.nat p,.nat left,.nat right,.nat limit,.nat n]]
      acceptedAdapterBody
      (listVal (((acceptedTest labels anchors p hp left right limit seed).1.toList).map vertexListVal))
      (acceptedAdapterFactor P n labels.length p left right limit*(acceptedTest labels anchors p hp left right limit seed).2) := by
  obtain ⟨tu,hu,hU⟩ := sample_union_body_execution P code labels anchors p hp seed left right
  let union := (Sampling.sampleUnionPreparedC labels anchors p hp seed left right).1
  have hlen : union.length≤n := Sampling.sampleUnionPreparedC_length labels anchors p hp seed left right
  have lengthRun := length_body_execution P code.h287 (union.map fun v => .nat v.val)
  simp only [List.length_map] at lengthRun
  have hLenB := lengthTime_bound P union.length
  have hLenFactor : lengthFactor P union.length≤lengthFactor P n := by
    unfold lengthFactor
    have h := scalarCeiling_mono union.length n hlen
    omega
  have hLengthBound := hLenB.trans (Nat.mul_le_mul_right (union.length+1) hLenFactor)
  let ctx := listVal [vertexListVal labels,vertexListVal anchors,.nat p,.nat left,.nat right,.nat limit,.nat n]
  let env0 := [doubleSeedVal seed,ctx]
  let env1 := vertexListVal union::env0
  let env2 := Value.nat union.length::env1
  have argsU : Evals P env0 [contextField 0,contextField 1,contextField 2,.var 0,contextField 3,contextField 4,contextField 6]
      [vertexListVal labels,vertexListVal anchors,.nat p,doubleSeedVal seed,.nat left,.nat right,.nat n] 43 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))
          (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))))
            (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))))) (Evals.nil _)))))))
  have runU := Eval.call argsU code.h288 hu
  have argsL : Evals P env1 [.var 0] [vertexListVal union] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have runL := Eval.call argsL code.h287 lengthRun
  have compare : Eval P env2 (.bin .le (.var 0) (listField 3 5)) (.nat (evalOp .le union.length limit))
      (11+scalarCost .le union.length limit) := Eval.bin .le (Eval.var rfl)
        (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))))
  have hCompare := le_threshold_cost_bound union.length n limit hlen
  have finish : BoundedRun P env2 acceptedChoose
      (listVal (((acceptedTest labels anchors p hp left right limit seed).1.toList).map vertexListVal))
      (20+thresholdCost n limit) := by
    by_cases hh : union.length≤limit
    · rw [show evalOp .le union.length limit=1 by simp [evalOp,hh]] at compare
      have pairRun : Eval P env2 (.pair (.var 1) .nil) (listVal [vertexListVal union]) 4 :=
        Eval.pair (Eval.var rfl) (Eval.nil _)
      have hall := Eval.ite_pos (no := .nil) (by decide : (1:Nat)≠0) compare pairRun
      refine ⟨11+scalarCost .le union.length limit+4+Nat.size 1+1,?_,?_⟩
      · simpa [acceptedChoose,acceptedTest,Costed.lengthC_spec,union,hh] using hall
      · simp only [Nat.size_one]; omega
    · rw [show evalOp .le union.length limit=0 by simp [evalOp,hh]] at compare
      have hall := Eval.ite_zero (yes := .pair (.var 1) .nil) compare (Eval.nil _)
      refine ⟨11+scalarCost .le union.length limit+1+1,?_,?_⟩
      · simpa [acceptedChoose,acceptedTest,Costed.lengthC_spec,union,hh] using hall
      · omega
  obtain ⟨tf,hf,hF⟩ := finish
  have hall := Eval.letE runU (Eval.letE runL hf)
  refine ⟨43+tu+P.length+1+(3+lengthTime P union.length+P.length+1+tf+1)+1,?_,?_⟩
  · simpa only [acceptedAdapterBody,env0,env1,env2,ctx] using hall
  · have hUF : sampleUnionFactor P n labels.length p left right≤acceptedAdapterFactor P n labels.length p left right limit := by unfold acceptedAdapterFactor; omega
    have hLF : lengthFactor P n≤acceptedAdapterFactor P n labels.length p left right limit := by unfold acceptedAdapterFactor; omega
    have hU' := hU.trans (Nat.mul_le_mul_right (Sampling.sampleUnionPreparedC labels anchors p hp seed left right).2 hUF)
    have hL' := hLengthBound.trans (Nat.mul_le_mul_right (union.length+1) hLF)
    have hOver : 2*P.length+70+thresholdCost n limit≤2*acceptedAdapterFactor P n labels.length p left right limit := by unfold acceptedAdapterFactor; omega
    dsimp only [union] at hL'
    simp only [acceptedTest,Costed.lengthC_spec]
    nlinarith

theorem accepted_source {n : Nat} (labels anchors : List (Fin n)) (p : Nat) (hp : 0<p)
    (pairs : List (Sampling.Seed p × Sampling.Seed p)) (left right limit : Nat) :
    Sampling.acceptedSamplesC labels anchors p hp pairs left right limit=
      Costed.filterMapM (acceptedTest labels anchors p hp left right limit) pairs := rfl

theorem accepted_body_execution (P : Program) (code : AcceptedCode P)
    {n : Nat} (labels anchors : List (Fin n)) (p : Nat) (hp : 0<p)
    (pairs : List (Sampling.Seed p × Sampling.Seed p)) (left right limit : Nat) :
    BoundedRun P [vertexListVal labels,vertexListVal anchors,.nat p,listVal (pairs.map doubleSeedVal),.nat left,.nat right,.nat limit,.nat n]
      acceptedBody (familyVal (Sampling.acceptedSamplesC labels anchors p hp pairs left right limit).1)
      (acceptedFactor P n labels.length p left right limit*(Sampling.acceptedSamplesC labels anchors p hp pairs left right limit).2) := by
  let ctx := listVal [vertexListVal labels,vertexListVal anchors,.nat p,.nat left,.nat right,.nat limit,.nat n]
  obtain ⟨t,ht,hT⟩ := flat_loop_execution P 290 289 acceptedAdapterBody code.h290 code.h289 code.h100
    doubleSeedVal vertexListVal (listify (acceptedTest labels anchors p hp left right limit)) pairs ctx
    (acceptedAdapterFactor P n labels.length p left right limit)
    (by intro seed hs; exact accepted_adapter_execution P code.toSampleCode labels anchors p hp left right limit seed)
  let env := [vertexListVal labels,vertexListVal anchors,Value.nat p,listVal (pairs.map doubleSeedVal),Value.nat left,Value.nat right,Value.nat limit,Value.nat n]
  have args : Evals P env [.var 3,exprList [.var 0,.var 1,.var 2,.var 4,.var 5,.var 6,.var 7]]
      [listVal (pairs.map doubleSeedVal),ctx] 47 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
        (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil _)))))))) (Evals.nil _))
  have run := Eval.call args code.h290 ht
  refine ⟨47+t+P.length+1,?_,?_⟩
  · simpa only [acceptedBody,accepted_source,familyVal,vertexListVal,listify_value,ctx,env] using run
  · have hList := listify_cost (acceptedTest labels anchors p hp left right limit) pairs
    have hT' := hT.trans (Nat.mul_le_mul_left _ hList)
    have hpos : 1≤(Sampling.acceptedSamplesC labels anchors p hp pairs left right limit).2 := by
      rw [accepted_source]
      cases pairs <;> simp only [Costed.filterMapM] <;> omega
    have hOver := Nat.mul_le_mul_left (P.length+48) hpos
    unfold acceptedFactor
    rw [accepted_source] at *
    nlinarith

theorem acceptedFactor_mono_labels (P : Program) (n a b p left right limit : Nat) (h : a≤b) :
    acceptedFactor P n a p left right limit≤acceptedFactor P n b p left right limit := by
  have hm := sampleUnionFactor_mono_labels P n a b p left right h
  unfold acceptedFactor acceptedAdapterFactor loopFactor
  omega

end SmallDiameterColoring.SIM14.Family15
