import SmallDiameterColoring.AcceptedSamplesProgram15
import SmallDiameterColoring.CapacityLists15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

def samplingRootBody : Expr :=
  .letE (.call 305 [contextField 0,contextField 1,.var 0,contextField 8])
    (.call 291 [listField 2 2,.var 0,listField 2 4,listField 2 5,listField 2 6,listField 2 7,
      .bin .mul (.lit Sampling.K) (listField 2 3),listField 2 8])
def samplingFlatBody : Expr := flatLoopBody 296 295

def samplingRootC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (labels : List (Fin n))
    (R p : Nat) (hp : 0<p) (pairs : List (Sampling.Seed p × Sampling.Seed p)) (left right : Nat)
    (r : Fin n) : Costed.Run (List (List (Fin n))) :=
  let anchors := Exec.anchorListC g s r
  let result := Sampling.acceptedSamplesC labels anchors.1 p hp pairs left right (Sampling.K*R)
  (result.1,anchors.2+result.2+1)

def samplingRootFactor (P : Program) (n R p left right : Nat) :=
  Capacity15.anchorFactor15 P n+acceptedFactor P n n p left right (Sampling.K*R)+
  scalarCeiling (Sampling.K*R+Sampling.K+R+3)+Sampling.K.size+2*P.length+150
def samplingFlatFactor (P : Program) (n R p left right : Nat) := loopFactor P (samplingRootFactor P n R p left right)

structure SamplingFamilyCode (P : Program) extends AcceptedCode P : Prop where
  h0 : lookup P 0=some memPairBody
  h14 : lookup P 14=some muScanBody
  h20 : lookup P 20=some ternaryBody15
  h303 : lookup P 303=some Capacity15.anchorFlagBody15
  h304 : lookup P 304=some Capacity15.anchorFilterBody15
  h305 : lookup P 305=some Capacity15.anchorBody15
  h295 : lookup P 295=some samplingRootBody
  h296 : lookup P 296=some samplingFlatBody

theorem sampling_root_body_execution (P : Program) (code : SamplingFamilyCode P)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (labels : List (Fin n))
    (R p : Nat) (hp : 0<p) (pairs : List (Sampling.Seed p × Sampling.Seed p)) (left right : Nat)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (hlabels : labels.length≤n) (r : Fin n) :
    BoundedRun P [.nat r.val,listVal [edgesVal g,stateVal s,vertexListVal labels,.nat R,.nat p,
      listVal (pairs.map doubleSeedVal),.nat left,.nat right,.nat n]] samplingRootBody
      (familyVal (samplingRootC g s labels R p hp pairs left right r).1)
      (samplingRootFactor P n R p left right*(samplingRootC g s labels R p hp pairs left right r).2) := by
  obtain ⟨ta,ha,hA⟩ := Capacity15.anchor_source_execution15 P code.h0 code.h14 code.h20 code.h303 code.h304
    code.h100 code.h101 g s hs he r
  let anchors := (Exec.anchorListC g s r).1
  have ha' : Eval P [edgesVal g,stateVal s,.nat r.val,.nat n] Capacity15.anchorBody15 (vertexListVal anchors) ta := by
    simpa only [anchors,vertexListVal,natsVal,List.map_map,Function.comp_def] using ha
  obtain ⟨tu,hu,hU⟩ := accepted_body_execution P code.toAcceptedCode labels anchors p hp pairs left right (Sampling.K*R)
  let ctx := listVal [edgesVal g,stateVal s,vertexListVal labels,.nat R,.nat p,listVal (pairs.map doubleSeedVal),.nat left,.nat right,.nat n]
  let env0 := [Value.nat r.val,ctx]
  let env1 := vertexListVal anchors::env0
  have argsA : Evals P env0 [contextField 0,contextField 1,.var 0,contextField 8]
      [edgesVal g,stateVal s,.nat r.val,.nat n] 24 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.var rfl) (Evals.cons
        (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))))))) (Evals.nil _))))
  have runA := Eval.call argsA code.h305 ha'
  have rRun : Eval P env1 (listField 2 3) (.nat R) 7 :=
    Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))
  have mulRun : Eval P env1 (.bin .mul (.lit Sampling.K) (listField 2 3)) (.nat (Sampling.K*R))
      (Sampling.K.size+8+scalarCost .mul Sampling.K R) := by
    convert Eval.bin BinOp.mul (Eval.lit (p := P) env1 Sampling.K) rRun using 1 <;> simp only [evalOp] <;> omega
  have argsU : Evals P env1 [listField 2 2,.var 0,listField 2 4,listField 2 5,listField 2 6,listField 2 7,
      .bin .mul (.lit Sampling.K) (listField 2 3),listField 2 8]
      [vertexListVal labels,vertexListVal anchors,.nat p,listVal (pairs.map doubleSeedVal),.nat left,.nat right,.nat (Sampling.K*R),.nat n]
      (74+Sampling.K.size+scalarCost .mul Sampling.K R) := by
    convert Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var (p := P) (env := env1) (i := 2) rfl))))
      (Evals.cons (Eval.var (p := P) (env := env1) (i := 0) rfl)
        (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var (p := P) (env := env1) (i := 2) rfl))))))
          (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var (p := P) (env := env1) (i := 2) rfl)))))))
            (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var (p := P) (env := env1) (i := 2) rfl))))))))
              (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var (p := P) (env := env1) (i := 2) rfl)))))))))
                (Evals.cons mulRun (Evals.cons
                  (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var (p := P) (env := env1) (i := 2) rfl))))))))))
                  (Evals.nil _)))))))) using 1 <;> omega
  have runU := Eval.call argsU code.h291 hu
  have hall := Eval.letE runA runU
  refine ⟨24+ta+P.length+1+(74+Sampling.K.size+scalarCost .mul Sampling.K R+tu+P.length+1)+1,?_,?_⟩
  · simpa only [samplingRootBody,samplingRootC,ctx,env0,env1,anchors] using hall
  · have hUM := acceptedFactor_mono_labels P n labels.length n p left right (Sampling.K*R) hlabels
    have hU' := hU.trans (Nat.mul_le_mul_right (Sampling.acceptedSamplesC labels anchors p hp pairs left right (Sampling.K*R)).2 hUM)
    have hAF : Capacity15.anchorFactor15 P n≤samplingRootFactor P n R p left right := by unfold samplingRootFactor; omega
    have hUF : acceptedFactor P n n p left right (Sampling.K*R)≤samplingRootFactor P n R p left right := by unfold samplingRootFactor; omega
    have hA' := hA.trans (Nat.mul_le_mul_right (Exec.anchorListC g s r).2 hAF)
    have hU'' := hU'.trans (Nat.mul_le_mul_right (Sampling.acceptedSamplesC labels anchors p hp pairs left right (Sampling.K*R)).2 hUF)
    have hMul : scalarCost .mul Sampling.K R≤scalarCeiling (Sampling.K*R+Sampling.K+R+3) := by
      apply scalarCost_bound BinOp.mul Sampling.K R (Sampling.K*R+Sampling.K+R+5) <;> (try simp only [evalOp]) <;> omega
    have hOver : 2*P.length+101+Sampling.K.size+scalarCost .mul Sampling.K R≤samplingRootFactor P n R p left right := by unfold samplingRootFactor; omega
    simp only [samplingRootC]
    nlinarith

theorem sampling_flat_body_execution (P : Program) (code : SamplingFamilyCode P)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (labels : List (Fin n))
    (R p : Nat) (hp : 0<p) (pairs : List (Sampling.Seed p × Sampling.Seed p)) (left right : Nat)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (hlabels : labels.length≤n) :
    BoundedRun P [vertexListVal labels,listVal [edgesVal g,stateVal s,vertexListVal labels,.nat R,.nat p,
      listVal (pairs.map doubleSeedVal),.nat left,.nat right,.nat n]] samplingFlatBody
      (familyVal (Costed.flatMapM (samplingRootC g s labels R p hp pairs left right) labels).1)
      (samplingFlatFactor P n R p left right*(Costed.flatMapM (samplingRootC g s labels R p hp pairs left right) labels).2) := by
  exact flat_loop_execution P 296 295 samplingRootBody code.h296 code.h295 code.h100
    (fun r : Fin n => Value.nat r.val) vertexListVal (samplingRootC g s labels R p hp pairs left right) labels
    (listVal [edgesVal g,stateVal s,vertexListVal labels,.nat R,.nat p,listVal (pairs.map doubleSeedVal),.nat left,.nat right,.nat n])
    (samplingRootFactor P n R p left right)
    (by intro r hr; exact sampling_root_body_execution P code g s labels R p hp pairs left right hs he hlabels r)

end SmallDiameterColoring.SIM14.Family15
