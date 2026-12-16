import SmallDiameterColoring.C65Solver18

namespace SmallDiameterColoring.D3C65.Solver18
open Exec D3 Sampling Parameters18 Preliminary18 Controller18

structure GoodExpansion18 (p : Problem18) (bs : List (Branch18 p)) : Prop where
  admissible : ∀b∈bs,Admissible18 b.child
  descent : ∀b∈bs,b.child.measure<p.measure
  sound : ∀b∈bs,∀f,b.child.Valid f → p.Valid (b.lift f)
  complete : ∀f,p.Valid f → ∃b∈bs,∃g,b.child.Valid g ∧ b.lift g=f

theorem same_branch_valid18 (p : Problem18) (s : State p.vertices) (f : Coloring p.vertices) :
    (sameBranch18 p s).child.Valid f ↔ SmallDiameterColoring.Valid p.graph.graph (sem s) f := Iff.rfl

theorem thresholds_positive18 {m : Nat} (large : largeCheck18 m=true) :
    0<delta18 m ∧ 0<longThreshold18 m ∧ 0<ceilThird (longThreshold18 m) := by
  have quant := quantitative18 m large
  have cover := SmallDiameterColoring.C65.Parameters17.ceil_cover m (q18 m) (by have:=quant.qLower; omega)
  change m≤q18 m*delta18 m at cover
  have dp : 0<delta18 m := by
    by_contra h
    have dz : delta18 m=0 := by omega
    rw [dz,Nat.mul_zero] at cover
    have := quant.positive
    omega
  have ep : 0<longThreshold18 m := lt_of_lt_of_le dp quant.thresholds
  refine ⟨dp,ep,?_⟩
  unfold ceilThird
  omega

theorem straight_branch_certified18 (p : Problem18) (hp : Admissible18 p)
    (large : largeCheck18 p.measure=true) (r : Choice18 p.vertices)
    (eligible : Eligible18 p.graph p.state r) (t : State p.vertices)
    (ht : t∈straightChildren18 p.graph p.state r) :
    Admissible18 (sameBranch18 p t).child ∧ (sameBranch18 p t).child.measure<p.measure ∧
    ∀f,(sameBranch18 p t).child.Valid f → p.Valid ((sameBranch18 p t).lift f) := by
  have closed := straight_children_closed18 p.graph p.state r t ht
  have progress := preliminary_straight_progress18 p.graph p.state r eligible t ht
  have positives := thresholds_positive18 large
  dsimp [Problem18.measure] at positives
  refine ⟨⟨hp.1,closed⟩,?_,?_⟩
  · change mu t<mu p.state
    cases r with
    | b1 v => have h := progress.2; change mu t+delta18 (mu p.state)≤mu p.state at h; omega
    | b2 v => have h := progress.2; change mu t+1≤mu p.state ∨ mu t+ceilThird (longThreshold18 (mu p.state))≤mu p.state at h; omega
    | b3 v => have h := progress.2; change mu t+1≤mu p.state ∨ mu t+ceilThird (longThreshold18 (mu p.state))≤mu p.state at h; omega
    | b4 v z =>
      have h := progress.2
      change mu t+(if p.graph.graph.Adj v z then delta18 (mu p.state) else longThreshold18 (mu p.state))≤mu p.state at h
      split_ifs at h <;> omega
  · intro f hf
    exact valid_of_restricts p.graph.graph _ _ f progress.1 hf

theorem macro_branches_certified18 (p : Problem18) (hp : Admissible18 p)
    (large : largeCheck18 p.measure=true) (quiet : quietCheck18 p.graph p.state=true)
    (trees : List (PhaseTree18 p.vertices)) (computed : ordinaryForest18 p.graph p.state=some trees) :
    GoodExpansion18 p ((trees.flatMap PhaseTree18.exits).map (sameBranch18 p)) := by
  obtain ⟨seeds,paths,actual,size,ready,result,description,count,cover,exits⟩ :=
    ordinary_phase_concrete18 p.graph p.state hp.2.1 hp.2.2 hp.1 large quiet
  have eq : actual=trees := Option.some.inj (result.symm.trans computed)
  rw [eq] at cover exits
  have spec : ∀t∈trees,∀s∈t.exits,Admissible18 (sameBranch18 p s).child ∧
      (sameBranch18 p s).child.measure<p.measure ∧
      ∀f,(sameBranch18 p s).child.Valid f → p.Valid ((sameBranch18 p s).lift f) := by
    intro t ht s hs
    obtain ⟨sat,hr,restrict,exit⟩ := exits t ht s hs
    have lost := Survival.lost_ternary_count p.state s restrict
    change lost18 p.state s+mu s=mu p.state at lost
    refine ⟨⟨hp.1,sat,hr⟩,?_,?_⟩
    · change mu s<mu p.state
      omega
    · intro f hf
      exact valid_of_restricts p.graph.graph _ _ f restrict hf
  constructor
  · intro b hb
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
    obtain ⟨t,ht,hst⟩ := List.mem_flatMap.mp hs
    exact (spec t ht s hst).1
  · intro b hb
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
    obtain ⟨t,ht,hst⟩ := List.mem_flatMap.mp hs
    exact (spec t ht s hst).2.1
  · intro b hb f hf
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
    obtain ⟨t,ht,hst⟩ := List.mem_flatMap.mp hs
    exact (spec t ht s hst).2.2 f hf
  · intro f hf
    obtain ⟨t,ht,s,hs,valid⟩ := (cover f).mp hf
    exact ⟨sameBranch18 p s,List.mem_map.mpr ⟨s,List.mem_flatMap.mpr ⟨t,ht,hs⟩,rfl⟩,f,valid,rfl⟩

end SmallDiameterColoring.D3C65.Solver18
