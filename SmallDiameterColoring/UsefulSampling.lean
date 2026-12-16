import SmallDiameterColoring.ConcreteSampleSize

namespace SmallDiameterColoring
namespace Sampling

def targetMiss {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat) (hp0 : 0 < p)
    (f : Coloring n) (c : Color) (r w : Fin n) (seed : Seed p × Seed p) : Bool :=
  pairMiss s p hp0 (Exec.capacityAssignment g s r w (D2.D (Exec.mu s)))
    (Exec.retainedOrigins g s (Exec.colorClass s f c) r w) seed.1 seed.2

theorem useful_target_failure {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat)
    (hp0 : 0 < p) (hp : PrimeModulus p) (hb : Exec.mu s ≤ p) (hl : cutoffM0 ≤ Exec.mu s)
    (f : Coloring n) (c : Color) (r w : Fin n)
    (hmany : (Exec.mu s+11)/12 ≤ (Exec.assignedUseful
      (Exec.retainedOrigins g s (Exec.colorClass s f c) r w)
      (Exec.capacityAssignment g s r w (D2.D (Exec.mu s)))).length) :
    32*(doubleSeeds p).countP (targetMiss g s p hp0 f c r w) < (doubleSeeds p).length := by
  apply assigned_target_failure s p hp0 hp hb hl (Exec.anchorList g s r)
    (Exec.retainedOrigins g s (Exec.colorClass s f c) r w)
    (Exec.capacityAssignment g s r w (D2.D (Exec.mu s)))
  · exact (Exec.finRange_nodup n).filter _
  · exact (Exec.colorClass_nodup s f c).filter _
  · exact Capacity.greedy_nodup _ _ _ _ ((Exec.finRange_nodup n).filter _)
  · intro pair hm
    exact (Capacity.greedy_incident _ _ _ _ pair hm).1
  · intro v hv
    exact (of_decide_eq_true (List.mem_filter.mp hv).2 : Exec.Ternary s v ∧ _).1
  · intro v hv
    exact ((Exec.colorClass_mem s f c v).mp (List.mem_filter.mp hv).1).1
  · intro z hz
    exact actual_weight_bound _ _ _ _ _ z
  · omega

theorem selected_pair_reduces {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat)
    (hp0 : 0 < p) (f : Coloring n) (c : Color) (hf : Valid g.graph (Exec.sem s) f)
    (r w : Fin n) (hr : r ∈ Exec.colorClass s f c) (hw : w ∈ Exec.colorClass s f c)
    (seed : Seed p × Seed p) (hhit : targetMiss g s p hp0 f c r w seed = false) :
    ¬ Exec.Ternary (Exec.pinChild g s (sampleUnion g s p hp0 r seed) f) w := by
  let ps := Exec.capacityAssignment g s r w (D2.D (Exec.mu s))
  let useful := Exec.retainedOrigins g s (Exec.colorClass s f c) r w
  have hpos : 0 < (coveredOrigins ps useful (select s p hp0 (rightCutoff p (Exec.mu s)) seed.2)).countP
      (select s p hp0 (leftCutoff p (Exec.mu s)) seed.1) := by
    have hh : ¬ (coveredOrigins ps useful (select s p hp0 (rightCutoff p (Exec.mu s)) seed.2)).countP
      (select s p hp0 (leftCutoff p (Exec.mu s)) seed.1) = 0 := by
      simpa only [targetMiss,pairMiss,decide_eq_false_iff_not] using hhit
    omega
  obtain ⟨u,hu,hleft⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨z,hpair,huse,hright⟩ := (coveredOrigins_mem ps useful _ u).mp hu
  have hinc := Capacity.greedy_incident (fun u z => decide (Exec.Incidence g s r w u z))
    (Exec.anchorList g s r) (Exec.originList s w) (D2.D (Exec.mu s)) (u,z) hpair
  have hi : Exec.Incidence g s r w u z := of_decide_eq_true hinc.2
  rcases hi with ⟨hne,hut,hwt,hrt,hzt,hrz,x,hroute⟩
  let union := sampleUnion g s p hp0 r seed
  have hus : u ∈ union := by
    apply (physicalUnion_mem _ _ u).mpr
    apply Or.inl
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨u,rfl⟩,decide_eq_true hut⟩,hleft⟩
  have hzs : z ∈ union := by
    apply (physicalUnion_mem _ _ z).mpr
    exact Or.inr (List.mem_filter.mpr ⟨hinc.1,hright⟩)
  have hvalid : Valid g.graph (Exec.sem (Exec.pinChild g s union f)) f :=
    (Exec.pinChild_valid g s union f f).mpr ⟨hf,by intro v hv; rfl⟩
  have huclass := (Exec.colorClass_mem s f c u).mp (List.mem_filter.mp huse).1
  have hwclass := (Exec.colorClass_mem s f c w).mp hw
  have hrclass := (Exec.colorClass_mem s f c r).mp hr
  exact Exec.route_direct g s _ f (Exec.saturate_spec g _).1 hvalid u w z x hroute
    (huclass.2.trans hwclass.2.symm)
    (Exec.anchor_color g s f hf r u z hrz (hrclass.2.trans huclass.2.symm))
    (Exec.pinChild_singleton g s union f f hvalid u hus)
    (Exec.pinChild_singleton g s union f f hvalid z hzs)

theorem useful_sampling_progress {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (p : Nat)
    (hp0 : 0 < p) (hp : PrimeModulus p) (hb : Exec.mu s ≤ p) (hl : cutoffM0 ≤ Exec.mu s)
    (hb1 : Exec.NoB1 g s (D2.D (Exec.mu s)))
    (f : Coloring n) (c : Color) (hf : Valid g.graph (Exec.sem s) f)
    (r : Fin n) (hr : r ∈ Exec.colorClass s f c)
    (hclass : Exec.mu s ≤ 3*(Exec.colorClass s f c).length)
    (htargets : (Exec.colorClass s f c).length ≤ 2*(Exec.goodTargets g s (Exec.colorClass s f c) r).length)
    (hmany : ∀ w ∈ Exec.goodTargets g s (Exec.colorClass s f c) r,
      (Exec.mu s+11)/12 ≤ (Exec.assignedUseful (Exec.retainedOrigins g s (Exec.colorClass s f c) r w)
        (Exec.capacityAssignment g s r w (D2.D (Exec.mu s)))).length) :
    ∃ seed ∈ doubleSeeds p, (sampleUnion g s p hp0 r seed).length ≤ K*D2.R (Exec.mu s) ∧
      Exec.mu (Exec.pinChild g s (sampleUnion g s p hp0 r seed) f)+(Exec.mu s+11)/12 ≤ Exec.mu s := by
  let targets := Exec.goodTargets g s (Exec.colorClass s f c) r
  let miss := fun seed => targets.countP (fun w => targetMiss g s p hp0 f c r w seed)
  have hm : 0 < Exec.mu s := by
    have hc : 0 < cutoffM0 := by decide
    omega
  have htarg : Exec.mu s ≤ 6*targets.length := by
    dsimp only [targets]
    omega
  have hW : 0 < targets.length := by omega
  have hN : 0 < (doubleSeeds p).length := by
    rw [doubleSeeds_length]
    exact Nat.mul_pos (Nat.mul_pos hp0 hp0) (Nat.mul_pos hp0 hp0)
  have hmiss : 32*Exec.sumOn (doubleSeeds p) miss ≤ targets.length*(doubleSeeds p).length :=
    missed_mean_bound (doubleSeeds p) targets _ (by
      intro w hw
      exact Nat.le_of_lt (useful_target_failure g s p hp0 hp hb hl f c r w (hmany w hw)))
  obtain ⟨seed,hseed,hsize,hmissed⟩ := small_progress_seed (doubleSeeds p) miss
    (fun seed => (sampleUnion g s p hp0 r seed).length) targets.length (D2.R (Exec.mu s))
    hN hW (D2.cubeCeil_positive _ hm) hmiss (sampleUnion_expected g s p hp0 hp hb hl r hb1)
  refine ⟨seed,hseed,hsize,?_⟩
  let hits := targets.filter fun w => !(targetMiss g s p hp0 f c r w seed)
  have hpartition : miss seed+hits.length = targets.length := by
    have hh := List.length_eq_countP_add_countP (fun w => targetMiss g s p hp0 f c r w seed) (l := targets)
    simpa [hits,← List.countP_eq_length_filter] using hh.symm
  have hprogress : (Exec.mu s+11)/12 ≤ hits.length :=
    target_progress_twelfth _ _ _ _ htarg hmissed hpartition
  have hlost := Exec.lost_list_progress s (Exec.pinChild g s (sampleUnion g s p hp0 r seed) f) hits
    (((Exec.colorClass_nodup s f c).filter _).filter _) (Exec.pinChild_restricts g s _ f) (by
      intro w hw
      have ht := List.mem_filter.mp hw
      have hwclass := (List.mem_filter.mp ht.1).1
      refine ⟨((Exec.colorClass_mem s f c w).mp hwclass).1,?_⟩
      apply selected_pair_reduces g s p hp0 f c hf r w hr hwclass seed
      simpa using ht.2)
  omega

end Sampling
end SmallDiameterColoring
