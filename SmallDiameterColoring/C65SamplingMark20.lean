import SmallDiameterColoring.C65SamplingTrim20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The sample is reusable material data, computed by sampleBody20. -/
def markPoint20 {n : Nat} (G : EGraph n) (r : Route n) (z : Fin n) : Costed.Run Bool :=
  let edge:=edge19 G r.a z
  let eq:=eq19 z.val r.v.val
  (edge.1 && !eq.1,edge.2+eq.2+3)

def markCtx20 {n : Nat} (G : EGraph n) (r : Route n) : Value :=
  listVal [edgesVal G,.nat r.a.val,.nat r.v.val]

def markPointBody20 : Expr :=
  .ite (.bin .eq (.var 0) (listField 1 2)) (.lit 0)
    (.call 0 [.pair (listField 1 1) (.var 0),listField 1 0])

def markPointFactor20 (P : Program) (n : Nat) : Nat := memFactor P (n+3)+P.length+100

theorem mark_point_eval20 {n : Nat} (P : Program) (code:lookup P 0=some memPairBody)
    (G : EGraph n) (r : Route n) (z : Fin n) :
    BoundedRun P [.nat z.val,markCtx20 G r] markPointBody20 (boolVal (markPoint20 G r z).1)
      (markPointFactor20 P n*(markPoint20 G r z).2) := by
  let env:=[Value.nat z.val,markCtx20 G r]
  have eq:Eval P env (.bin .eq (.var 0) (listField 1 2)) (.nat (evalOp .eq z.val r.v.val))
      (6+scalarCost .eq z.val r.v.val) := Eval.bin .eq (Eval.var rfl)
        (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
  obtain ⟨te,he,hE⟩:=memPair_body_execution P code (indexPair (r.a,z)) (G.edges.map indexPair) (n+3)
    (by have:=r.a.isLt;have:=z.isLt;simp only [indexPair];omega)
    (by intro x hx;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx;have:=v.1.isLt;have:=v.2.isLt;simp only [indexPair];omega)
  rw [memC_indexPair] at he hE
  have same:(memC (r.a,z) G.edges).1=(edge19 G r.a z).1 := by
    apply Bool.eq_iff_iff.mpr
    simp only [memC_result,edge_value19,decide_eq_true_eq,EGraph.graph]
  rw [same] at he
  have paid:=Nat.mul_le_mul_left (memFactor P (n+3)) (pair_counter_dominates20 (r.a,z) G.edges)
  have args:Evals P env [.pair (listField 1 1) (.var 0),listField 1 0]
      [pairVal (indexPair (r.a,z)),edgesVal G] 12 :=
    Evals.cons (Eval.pair (Eval.fst (Eval.snd (Eval.var rfl))) (Eval.var rfl))
      (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
  have edge:=Eval.call args code he
  by_cases h:z.val=r.v.val
  · rw [show evalOp .eq z.val r.v.val=1 by simp [evalOp,h]] at eq
    refine ⟨(6+scalarCost .eq z.val r.v.val)+1+2,?_,?_⟩
    · simpa [markPointBody20,markPoint20,eq19,h,boolVal,env,Nat.size_one] using
        Eval.ite_pos (no:=.call 0 [.pair (listField 1 1) (.var 0),listField 1 0])
          (by decide:(1:Nat)≠0) eq (Eval.lit _ 0)
    · unfold markPointFactor20 markPoint20
      dsimp only [eq19]
      nlinarith
  · rw [show evalOp .eq z.val r.v.val=0 by simp [evalOp,h]] at eq
    refine ⟨(6+scalarCost .eq z.val r.v.val)+(12+te+P.length+1)+1,?_,?_⟩
    · simpa [markPointBody20,markPoint20,eq19,h,boolVal,env] using Eval.ite_zero (yes:=.lit 0) eq edge
    · unfold markPointFactor20 markPoint20 edge19
      dsimp only [eq19]
      nlinarith

def markedSample20 {n : Nat} (G : EGraph n) (r : Route n) (seeds : List (Fin n)) : Costed.Run Bool :=
  let kept:=Costed.filterM (markPoint20 G r) seeds
  (!kept.1.isEmpty,kept.2+5)

theorem marked_sample_any20 {n : Nat} (G : EGraph n) (r : Route n) (seeds : List (Fin n)) :
    (markedSample20 G r seeds).1=seeds.any (fun z => (markPoint20 G r z).1) := by
  simp only [markedSample20,Costed.filterM_value]
  induction seeds with
  | nil => rfl
  | cons z zs ih => cases h:(markPoint20 G r z).1 <;> simp [h,ih]

theorem mark_cached_sample_value20 {n p : Nat} (G : EGraph n) (s : State n) (hp:0<p)
    (seed:Sampling.Seed p) (j:Nat) (r : Route n) :
    (markedSample20 G r (sampleC19 s hp seed j).1).1=(marked19 G s hp j seed r).1 := by
  rw [marked_sample_any20,marked_value19,sample_value19]
  apply Bool.eq_iff_iff.mpr
  simp [Sampling.sample,Sampling.ternaryVertices,List.any_eq_true,markPoint20,edge_value19,eq19,
    eligible_vertices_member17,EligibleLabel,Sampling.rawLabel,selectedLabel17,Fin.ext_iff]
  aesop

def markScan20 : Expr := filterLoopBody 9431 9430
def markedSampleBody20 : Expr :=
  .letE (.call 9431 [.var 2,exprList [.var 1,listField 0 1,listField 0 0]])
    (.ite (.isnil (.var 0)) (.lit 0) (.lit 1))

def markedFactor20 (P : Program) (n : Nat) : Nat := loopFactor P (markPointFactor20 P n)+P.length+100

theorem marked_sample_eval20 {n : Nat} (P : Program) (h0:lookup P 0=some memPairBody)
    (h9430:lookup P 9430=some markPointBody20) (h9431:lookup P 9431=some markScan20)
    (G : EGraph n) (r : Route n) (seeds : List (Fin n)) :
    BoundedRun P [routeVal20 r,edgesVal G,vertexListVal seeds] markedSampleBody20
      (boolVal (markedSample20 G r seeds).1) (markedFactor20 P n*(markedSample20 G r seeds).2) := by
  let kept:=Costed.filterM (markPoint20 G r) seeds
  obtain ⟨tf,hf,hF⟩:=filter_loop_execution P 9431 9430 markPointBody20 h9431 h9430 (fun z:Fin n=>Value.nat z.val)
    (markPoint20 G r) seeds (markCtx20 G r) (markPointFactor20 P n)
    (by intro z hz;exact mark_point_eval20 P h0 G r z)
  let env0:=[routeVal20 r,edgesVal G,vertexListVal seeds]
  let env1:=vertexListVal kept.1::env0
  have args:Evals P env0 [.var 2,exprList [.var 1,listField 0 1,listField 0 0]]
      [vertexListVal seeds,markCtx20 G r] 17 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.fst (Eval.snd (Eval.var rfl))) (Eval.pair (Eval.fst (Eval.var rfl)) (Eval.nil _)))) (Evals.nil _))
  have filtered:=Eval.call args h9431 hf
  have finish:BoundedRun P env1 (.ite (.isnil (.var 0)) (.lit 0) (.lit 1)) (boolVal (!kept.1.isEmpty)) 6 := by
    cases h:kept.1 with
    | nil =>
      have test:Eval P env1 (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (by simpa [env1,h,vertexListVal] using Eval.var (p:=P) (env:=env1) (i:=0) rfl)
      refine ⟨5,?_,by decide⟩
      simpa [h,boolVal,Nat.size_one] using Eval.ite_pos (no:=.lit 1) (by decide:(1:Nat)≠0) test (Eval.lit _ 0)
    | cons z zs =>
      have test:Eval P env1 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (by simpa [env1,h,vertexListVal] using Eval.var (p:=P) (env:=env1) (i:=0) rfl)
      refine ⟨5,?_,by decide⟩
      simpa [h,boolVal,Nat.size_one] using Eval.ite_zero (yes:=.lit 0) test (Eval.lit _ 1)
  obtain ⟨tt,ht,hT⟩:=finish
  refine ⟨17+tf+P.length+1+tt+1,?_,?_⟩
  · simpa only [markedSampleBody20,markedSample20,kept,env0,env1] using Eval.letE filtered ht
  · unfold markedFactor20 markedSample20
    dsimp only [kept] at *
    nlinarith

def markEntries20 : Program := [(9430,markPointBody20),(9431,markScan20),(9432,markedSampleBody20)]
def markProgram20 : Program := trimProgram20++markEntries20

theorem marked_sample_closed_eval20 {n : Nat} (G : EGraph n) (r : Route n) (seeds : List (Fin n)) :
    BoundedRun markProgram20 [routeVal20 r,edgesVal G,vertexListVal seeds] markedSampleBody20
      (boolVal (markedSample20 G r seeds).1) (markedFactor20 markProgram20 n*(markedSample20 G r seeds).2) :=
  marked_sample_eval20 markProgram20 rfl rfl rfl G r seeds

end SmallDiameterColoring.D3C65.SamplingRAM20
