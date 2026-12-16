import SmallDiameterColoring.UsefulSampling

namespace SmallDiameterColoring
namespace Sampling

def compositionM0 : Nat := max D2.absoluteM0 cutoffM0

theorem fullFamily_progressCover {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (initial p : Nat) (hp0 : 0 < p) (hp : PrimeModulus p) (hb : Exec.mu s ≤ p)
    (_hupper : p ≤ 2*Exec.mu s) (hd : Exec.DiameterTwo g) (hs : Exec.Saturated g s)
    (hne : ¬ Exec.HasEmpty s) (hb1 : Exec.NoB1 g s (D2.D (Exec.mu s)))
    (hb2 : Exec.NoB2 g s (D2.E initial (Exec.mu s)))
    (hactive : D2.Active initial (Exec.mu s) compositionM0) :
    ProgressCover g s (fullFamily g s p hp0) := by
  have hconditions := D2.active_conditions initial (Exec.mu s) compositionM0 hactive
  have hlarge : cutoffM0 ≤ Exec.mu s := by
    have hh := Nat.le_max_right D2.absoluteM0 cutoffM0
    have hx : max D2.absoluteM0 cutoffM0 < Exec.mu s := hconditions.1
    omega
  have hold : D2.Active initial (Exec.mu s) D2.absoluteM0 := by
    have hh := Nat.le_max_left D2.absoluteM0 cutoffM0
    unfold D2.Active D2.smallCutoff
    apply Nat.max_lt.mpr
    exact ⟨Nat.lt_of_le_of_lt hh hconditions.1,hconditions.2⟩
  intro f hf
  let c := Exec.largestColor s f
  have hclass : Exec.mu s ≤ 3*(Exec.colorClass s f c).length := Exec.largestClass_bound s f
  obtain ⟨r,hr,hroot,htargets,horigins⟩ := Exec.active_useful_root g s f hf initial hd hs hne hb2 hold
  have hrU : r ∈ ternaryVertices s := List.mem_filter.mpr
    ⟨List.mem_ofFn.mpr ⟨r,rfl⟩,decide_eq_true ((Exec.colorClass_mem s f c r).mp hr).1⟩
  rcases Exec.source_target_dichotomy g s f c hf r (D2.D (Exec.mu s)) hr hclass horigins with hinverse | hsampling
  · obtain ⟨w,hw,hprogress⟩ := hinverse
    have hwclass := (List.mem_filter.mp hw).1
    have hwU : w ∈ ternaryVertices s := List.mem_filter.mpr
      ⟨List.mem_ofFn.mpr ⟨w,rfl⟩,decide_eq_true ((Exec.colorClass_mem s f c w).mp hwclass).1⟩
    refine ⟨Exec.reversalSeeds g s r w (D2.D (Exec.mu s)),?_,?_⟩
    · apply List.mem_append.mpr
      exact Or.inl (List.mem_flatMap.mpr ⟨r,hrU,List.mem_map.mpr ⟨w,hwU,rfl⟩⟩)
    · have ht := (hprogress f (by intro v hv; rfl)).2
      omega
  · obtain ⟨seed,hseed,hsize,hprogress⟩ := useful_sampling_progress g s p hp0 hp hb hlarge hb1
      f c hf r hr hclass htargets hsampling
    refine ⟨sampleUnion g s p hp0 r seed,?_,by omega⟩
    apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_flatMap.mpr
    refine ⟨r,hrU,List.mem_filterMap.mpr ⟨seed,hseed,?_⟩⟩
    change (if (sampleUnion g s p hp0 r seed).length ≤ K*D2.R (Exec.mu s)
      then some (sampleUnion g s p hp0 r seed) else none) = some (sampleUnion g s p hp0 r seed)
    simp only [hsize,ite_true]

theorem fullFamily_candidate_solutions {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (initial p : Nat) (hp0 : 0 < p) (hp : PrimeModulus p) (hb : Exec.mu s ≤ p)
    (hupper : p ≤ 2*Exec.mu s) (hd : Exec.DiameterTwo g) (hs : Exec.Saturated g s)
    (hne : ¬ Exec.HasEmpty s) (hb1 : Exec.NoB1 g s (D2.D (Exec.mu s)))
    (hb2 : Exec.NoB2 g s (D2.E initial (Exec.mu s)))
    (hactive : D2.Active initial (Exec.mu s) compositionM0) (f : Coloring n) :
    Valid g.graph (Exec.sem s) f ↔
      ∃ t ∈ candidates g s (fullFamily g s p hp0), Valid g.graph (Exec.sem t) f :=
  candidate_solutions g s (fullFamily g s p hp0)
    (fullFamily_progressCover g s initial p hp0 hp hb hupper hd hs hne hb1 hb2 hactive) f

end Sampling
end SmallDiameterColoring

