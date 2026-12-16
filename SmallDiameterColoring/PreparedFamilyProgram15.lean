import SmallDiameterColoring.PreparedFamilyBodies15
import SmallDiameterColoring.CapacityFinal15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

def inversionAdapterFactor (P : Program) (n D : Nat) := Capacity15.reversalFactor15 P n D+P.length+34
def inversionRootFactor (P : Program) (n D : Nat) := loopFactor P (inversionAdapterFactor P n D)+P.length+36
def inversionFactor (P : Program) (n D : Nat) := loopFactor P (inversionRootFactor P n D)
def preparedFamilyFactor (P : Program) (n D R p left right : Nat) :=
  inversionFactor P n D+samplingFlatFactor P n R p left right+4*P.length+140

structure PreparedFamilyCode (P : Program) extends SamplingFamilyCode P : Prop where
  reversalCode : Capacity15.ReversalCode15 P
  h312 : lookup P 312=some Capacity15.reversalBody15
  h292 : lookup P 292=some inversionRowBody
  h293 : lookup P 293=some inversionRootBody
  h294 : lookup P 294=some inversionFlatBody
  h297 : lookup P 297=some preparedFamilyBody15
  h298 : lookup P 298=some reversalAdapterBody

theorem reversal_adapter_execution (P : Program) (code : PreparedFamilyCode P)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (r w : Fin n) (D : Nat) :
    BoundedRun P [.nat w.val,listVal [.nat r.val,edgesVal g,stateVal s,.nat D,.nat n]] reversalAdapterBody
      (vertexListVal (Sampling.reversalSeedsC g s r w D).1)
      (inversionAdapterFactor P n D*(Sampling.reversalSeedsC g s r w D).2) := by
  obtain ⟨t,ht,hT⟩ := Capacity15.reversal_source_execution15 P code.reversalCode g s hs he r w D
  have ht' : Eval P [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat D,.nat n]
      Capacity15.reversalBody15 (vertexListVal (Sampling.reversalSeedsC g s r w D).1) t := by
    simpa only [vertexListVal,natsVal,List.map_map,Function.comp_def] using ht
  let env := [Value.nat w.val,listVal [.nat r.val,edgesVal g,stateVal s,.nat D,.nat n]]
  have args : Evals P env [contextField 1,contextField 2,contextField 0,.var 0,contextField 3,contextField 4]
      [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat D,.nat n] 33 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
        (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))
            (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Evals.nil _))))))
  have hall := Eval.call args code.h312 ht'
  refine ⟨33+t+P.length+1,hall,?_⟩
  have hpos : 1≤(Sampling.reversalSeedsC g s r w D).2 := by simp only [Sampling.reversalSeedsC]; omega
  have hOver := Nat.mul_le_mul_left (P.length+34) hpos
  unfold inversionAdapterFactor
  nlinarith

theorem inversion_row_execution (P : Program) (code : PreparedFamilyCode P)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (r : Fin n) (D : Nat) (labels : List (Fin n)) :
    BoundedRun P [vertexListVal labels,listVal [.nat r.val,edgesVal g,stateVal s,.nat D,.nat n]] inversionRowBody
      (familyVal (Costed.mapM (fun w => Sampling.reversalSeedsC g s r w D) labels).1)
      (loopFactor P (inversionAdapterFactor P n D)*(Costed.mapM (fun w => Sampling.reversalSeedsC g s r w D) labels).2) := by
  exact map_loop_execution P 292 298 reversalAdapterBody code.h292 code.h298
    (fun v : Fin n => Value.nat v.val) vertexListVal (fun w => Sampling.reversalSeedsC g s r w D) labels
    (listVal [.nat r.val,edgesVal g,stateVal s,.nat D,.nat n]) (inversionAdapterFactor P n D)
    (by intro w hw; exact reversal_adapter_execution P code g s hs he r w D)

theorem inversion_root_execution (P : Program) (code : PreparedFamilyCode P)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (r : Fin n) (D : Nat) (labels : List (Fin n)) :
    BoundedRun P [.nat r.val,listVal [edgesVal g,stateVal s,vertexListVal labels,.nat D,.nat n]] inversionRootBody
      (familyVal (Costed.mapM (fun w => Sampling.reversalSeedsC g s r w D) labels).1)
      (inversionRootFactor P n D*(Costed.mapM (fun w => Sampling.reversalSeedsC g s r w D) labels).2) := by
  obtain ⟨t,ht,hT⟩ := inversion_row_execution P code g s hs he r D labels
  let env := [Value.nat r.val,listVal [edgesVal g,stateVal s,vertexListVal labels,.nat D,.nat n]]
  have args : Evals P env [contextField 2,exprList [.var 0,contextField 0,contextField 1,contextField 3,contextField 4]]
      [vertexListVal labels,listVal [.nat r.val,edgesVal g,stateVal s,.nat D,.nat n]] 35 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
      (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.fst (Eval.var rfl))
        (Eval.pair (Eval.fst (Eval.snd (Eval.var rfl))) (Eval.pair (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))
          (Eval.pair (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Eval.nil _)))))) (Evals.nil _))
  have hall := Eval.call args code.h292 ht
  refine ⟨35+t+P.length+1,hall,?_⟩
  have hpos : 1≤(Costed.mapM (fun w => Sampling.reversalSeedsC g s r w D) labels).2 := by
    cases labels <;> simp only [Costed.mapM] <;> omega
  have hOver := Nat.mul_le_mul_left (P.length+36) hpos
  unfold inversionRootFactor
  nlinarith

theorem inversion_flat_execution (P : Program) (code : PreparedFamilyCode P)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (D : Nat) (labels : List (Fin n)) :
    BoundedRun P [vertexListVal labels,listVal [edgesVal g,stateVal s,vertexListVal labels,.nat D,.nat n]] inversionFlatBody
      (familyVal (Costed.flatMapM (fun r => Costed.mapM (fun w => Sampling.reversalSeedsC g s r w D) labels) labels).1)
      (inversionFactor P n D*(Costed.flatMapM (fun r => Costed.mapM (fun w => Sampling.reversalSeedsC g s r w D) labels) labels).2) := by
  exact flat_loop_execution P 294 293 inversionRootBody code.h294 code.h293 code.h100
    (fun v : Fin n => Value.nat v.val) vertexListVal
    (fun r => Costed.mapM (fun w => Sampling.reversalSeedsC g s r w D) labels) labels
    (listVal [edgesVal g,stateVal s,vertexListVal labels,.nat D,.nat n]) (inversionRootFactor P n D)
    (by intro r hr; exact inversion_root_execution P code g s hs he r D labels)

theorem prepared_family_body_execution (P : Program) (code : PreparedFamilyCode P)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (labels : List (Fin n))
    (D R p : Nat) (hp : 0<p) (pairs : List (Sampling.Seed p × Sampling.Seed p)) (left right : Nat)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) (hlabels : labels.length≤n) :
    BoundedRun P [edgesVal g,stateVal s,vertexListVal labels,.nat D,.nat R,.nat p,listVal (pairs.map doubleSeedVal),.nat left,.nat right,.nat n]
      preparedFamilyBody15 (familyVal (Sampling.fullFamilyPreparedC g s labels D R p hp pairs left right).1)
      (preparedFamilyFactor P n D R p left right*(Sampling.fullFamilyPreparedC g s labels D R p hp pairs left right).2) := by
  obtain ⟨ti,hi,hI⟩ := inversion_flat_execution P code g s hs he D labels
  obtain ⟨ts,hsm,hS⟩ := sampling_flat_body_execution P code.toSamplingFamilyCode g s labels R p hp pairs left right hs he hlabels
  let inversion := Costed.flatMapM (fun r => Costed.mapM (fun w => Sampling.reversalSeedsC g s r w D) labels) labels
  let sampling := Costed.flatMapM (samplingRootC g s labels R p hp pairs left right) labels
  have hSource : Sampling.fullFamilyPreparedC g s labels D R p hp pairs left right=
      ((Exec.appendC inversion.1 sampling.1).1,inversion.2+sampling.2+(Exec.appendC inversion.1 sampling.1).2+3) := rfl
  let env0 := [edgesVal g,stateVal s,vertexListVal labels,Value.nat D,Value.nat R,Value.nat p,listVal (pairs.map doubleSeedVal),Value.nat left,Value.nat right,Value.nat n]
  let env1 := familyVal inversion.1::env0
  let env2 := familyVal sampling.1::env1
  have argsI : Evals P env0 [.var 2,exprList [.var 0,.var 1,.var 2,.var 3,.var 9]]
      [vertexListVal labels,listVal [edgesVal g,stateVal s,vertexListVal labels,.nat D,.nat n]] 32 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil _)))))) (Evals.nil _))
  have runI := Eval.call argsI code.h294 hi
  have argsS : Evals P env1 [.var 3,exprList [.var 1,.var 2,.var 3,.var 5,.var 6,.var 7,.var 8,.var 9,.var 10]]
      [vertexListVal labels,listVal [edgesVal g,stateVal s,vertexListVal labels,.nat R,.nat p,listVal (pairs.map doubleSeedVal),.nat left,.nat right,.nat n]] 77 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
        (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
          (Eval.pair (Eval.var rfl) (Eval.nil _)))))))))) (Evals.nil _))
  have runS := Eval.call argsS code.h296 hsm
  have argsA : Evals P env2 [.var 1,.var 0] [familyVal inversion.1,familyVal sampling.1] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runA := Eval.call argsA code.h100 (append_body_execution P code.h100 (inversion.1.map vertexListVal) (sampling.1.map vertexListVal))
  have hall := Eval.letE runI (Eval.letE runS runA)
  refine ⟨32+ti+P.length+1+(77+ts+P.length+1+
    (6+appendTime P (inversion.1.map vertexListVal).length+P.length+1)+1)+1,?_,?_⟩
  · simpa only [preparedFamilyBody15,hSource,(Exec.appendC_spec _ _).1,List.map_append,familyVal,vertexListVal,
      inversion,sampling,env0,env1,env2] using hall
  · have hIF : inversionFactor P n D≤preparedFamilyFactor P n D R p left right := by unfold preparedFamilyFactor; omega
    have hSF : samplingFlatFactor P n R p left right≤preparedFamilyFactor P n D R p left right := by unfold preparedFamilyFactor; omega
    have hAF : P.length+20≤preparedFamilyFactor P n D R p left right := by unfold preparedFamilyFactor; omega
    have hI' := hI.trans (Nat.mul_le_mul_right inversion.2 hIF)
    have hS' := hS.trans (Nat.mul_le_mul_right sampling.2 hSF)
    have hA : appendTime P inversion.1.length≤(P.length+20)*(Exec.appendC inversion.1 sampling.1).2 := by
      rw [(Exec.appendC_spec _ _).2]
      unfold appendTime
      nlinarith
    have hA' := hA.trans (Nat.mul_le_mul_right (Exec.appendC inversion.1 sampling.1).2 hAF)
    have hOver : 3*P.length+120≤3*preparedFamilyFactor P n D R p left right := by unfold preparedFamilyFactor; omega
    rw [hSource]
    simp only [List.length_map]
    nlinarith

end SmallDiameterColoring.SIM14.Family15
