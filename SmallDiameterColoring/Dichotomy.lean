import SmallDiameterColoring.UsefulRoots
import SmallDiameterColoring.ActiveRegime

namespace SmallDiameterColoring
namespace Exec

def originList {n : Nat} (s : State n) (w : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun u => decide (Ternary s u ∧ u ≠ w)

def anchorList {n : Nat} (g : EGraph n) (s : State n) (r : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun z => decide (Ternary s z ∧ g.graph.Adj r z)

def capacityAssignment {n : Nat} (g : EGraph n) (s : State n) (r w : Fin n) (D : Nat) : Capacity.Pairs n :=
  Capacity.greedy (fun u z => decide (Incidence g s r w u z)) (anchorList g s r) D (originList s w)

def reversalSeeds {n : Nat} (g : EGraph n) (s : State n) (r w : Fin n) (D : Nat) : List (Fin n) :=
  w :: saturatedAnchors (anchorList g s r) (capacityAssignment g s r w D) D

theorem anchorList_length {n : Nat} (g : EGraph n) (s : State n) (r : Fin n) :
    (anchorList g s r).length = degreeU g s r := by
  unfold anchorList degreeU
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro z hz
  simp only [decide_eq_true_eq,and_comm]

theorem originList_length {n : Nat} (s : State n) (w : Fin n) : (originList s w).length ≤ mu s := by
  unfold originList
  rw [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro u hu h
  exact decide_eq_true (of_decide_eq_true h : Ternary s u ∧ u ≠ w).1

theorem retained_source {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n) (c : Color)
    (r w u : Fin n) (hu : u ∈ retainedOrigins g s (colorClass s f c) r w) : u ∈ originList s w := by
  have hm := List.mem_filter.mp hu
  have hc := (colorClass_mem s f c u).mp hm.1
  cases hx : commonWitness g s u w with
  | none => simp [retained,hx] at hm
  | some x =>
    have hh := commonWitness_some g s u w x hx
    exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨u,rfl⟩,decide_eq_true ⟨hc.1,hh.1⟩⟩

theorem retained_anchor {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n) (c : Color)
    (hf : Valid g.graph (sem s) f) (r w u : Fin n) (hr : r ∈ colorClass s f c)
    (hw : w ∈ colorClass s f c) (hu : u ∈ retainedOrigins g s (colorClass s f c) r w) :
    ∃ z ∈ anchorList g s r, Incidence g s r w u z := by
  obtain ⟨z,hz⟩ := retained_incidence g s f c hf r w u hr hw hu
  refine ⟨z,?_,hz⟩
  exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨z,rfl⟩,decide_eq_true ⟨hz.2.2.2.2.1,hz.2.2.2.2.2.1⟩⟩

theorem reversal_progress {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n) (c : Color)
    (hf : Valid g.graph (sem s) f) (r w : Fin n) (D : Nat)
    (hr : r ∈ colorClass s f c) (hw : w ∈ colorClass s f c)
    (hclass : mu s ≤ 3*(colorClass s f c).length)
    (hmany : (colorClass s f c).length ≤ 4*(unassignedUseful
      (retainedOrigins g s (colorClass s f c) r w) (capacityAssignment g s r w D)).length)
    (guess : Coloring n) (hg : ∀ v ∈ reversalSeeds g s r w D, f v = guess v) :
    Valid g.graph (sem (pinChild g s (reversalSeeds g s r w D) guess)) f ∧
      mu (pinChild g s (reversalSeeds g s r w D) guess)+(mu s+11)/12 ≤ mu s := by
  have hv := (pinChild_valid g s (reversalSeeds g s r w D) guess f).mpr ⟨hf,hg⟩
  refine ⟨hv,?_⟩
  apply inverse_mu_twelfth g s _ (colorClass s f c).length _ hclass hmany
  apply inverse_unassigned_progress g s f guess r w (originList s w) (anchorList g s r)
    (retainedOrigins g s (colorClass s f c) r w) D
  · exact (finRange_nodup n).filter _
  · exact (colorClass_nodup s f c).filter _
  · intro u hu; exact retained_source g s f c r w u hu
  · intro u hu; exact retained_anchor g s f c hf r w u hr hw hu
  · exact hf
  · intro u hu
    have hm := List.mem_filter.mp hu
    exact ((colorClass_mem s f c u).mp hm.1).2.trans ((colorClass_mem s f c w).mp hw).2.symm
  · exact ((colorClass_mem s f c r).mp hr).2.trans ((colorClass_mem s f c w).mp hw).2.symm
  · exact hg

theorem reversal_seeds_bound {n : Nat} (g : EGraph n) (s : State n) (r w : Fin n)
    (D : Nat) (hd : 0 < D) : (reversalSeeds g s r w D).length ≤ 1+mu s/D := by
  exact saturated_seed_bound _ (anchorList g s r) (originList s w) D (mu s)
    ((finRange_nodup n).filter _) hd (originList_length s w) w

theorem source_target_dichotomy {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n) (c : Color)
    (hf : Valid g.graph (sem s) f) (r : Fin n) (D : Nat)
    (hr : r ∈ colorClass s f c) (hclass : mu s ≤ 3*(colorClass s f c).length)
    (horigins : ∀ w ∈ goodTargets g s (colorClass s f c) r,
      (colorClass s f c).length ≤ 2*(retainedOrigins g s (colorClass s f c) r w).length) :
    (∃ w ∈ goodTargets g s (colorClass s f c) r, ∀ guess : Coloring n,
      (∀ v ∈ reversalSeeds g s r w D, f v = guess v) →
      Valid g.graph (sem (pinChild g s (reversalSeeds g s r w D) guess)) f ∧
        mu (pinChild g s (reversalSeeds g s r w D) guess)+(mu s+11)/12 ≤ mu s) ∨
    (∀ w ∈ goodTargets g s (colorClass s f c) r,
      (mu s+11)/12 ≤ (assignedUseful (retainedOrigins g s (colorClass s f c) r w)
        (capacityAssignment g s r w D)).length) := by
  classical
  by_cases hfirst : ∃ w ∈ goodTargets g s (colorClass s f c) r,
      (colorClass s f c).length ≤ 4*(unassignedUseful
        (retainedOrigins g s (colorClass s f c) r w) (capacityAssignment g s r w D)).length
  · obtain ⟨w,hw,hmany⟩ := hfirst
    refine Or.inl ⟨w,hw,?_⟩
    intro guess hg
    exact reversal_progress g s f c hf r w D hr (List.mem_filter.mp hw).1 hclass hmany guess hg
  · apply Or.inr
    intro w hw
    have hnot : 4*(unassignedUseful (retainedOrigins g s (colorClass s f c) r w)
        (capacityAssignment g s r w D)).length < (colorClass s f c).length := by
      have hh : ¬ (colorClass s f c).length ≤ 4*(unassignedUseful
        (retainedOrigins g s (colorClass s f c) r w) (capacityAssignment g s r w D)).length :=
        fun hm => hfirst ⟨w,hw,hm⟩
      omega
    have ha := second_case_assigned _ _ _ (horigins w hw) hnot
    omega

theorem active_useful_root {n : Nat} (g : EGraph n) (s : State n) (f : Coloring n)
    (hf : Valid g.graph (sem s) f) (initial : Nat) (hd : DiameterTwo g)
    (hs : Saturated g s) (hne : ¬ HasEmpty s) (hb2 : NoB2 g s (D2.E initial (mu s)))
    (hactive : D2.Active initial (mu s) D2.absoluteM0) :
    let a := colorClass s f (largestColor s f)
    ∃ r ∈ a, rootLoss g s a r ≤ a.length*D2.E initial (mu s) ∧
      a.length ≤ 2*(goodTargets g s a r).length ∧
      ∀ w ∈ goodTargets g s a r, a.length ≤ 2*(retainedOrigins g s a r w).length := by
  apply useful_root g s f hf _ hd hs hne hb2
  have hh := D2.active_E_bound initial (mu s) hactive
  have hm := Nat.mul_le_mul_right 24 hh
  have hdv := Nat.div_mul_le_self (mu s) 24
  omega

theorem saturated_cube_bound (D measure count : Nat) (hpos : 0 < measure)
    (hd : measure^2 ≤ D^3) (hc : D*count ≤ measure) : count^3 ≤ measure := by
  have ha := Nat.mul_le_mul_right (count^3) hd
  have hb := Nat.pow_le_pow_left hc 3
  rw [Nat.mul_pow] at hb
  have hm : measure^2*count^3 ≤ measure^2*measure := by
    exact Nat.le_trans ha (by simpa [Nat.pow_succ] using hb)
  exact Nat.le_of_mul_le_mul_left hm (Nat.pow_pos hpos)

theorem capacity_saturated_cube {n : Nat} (g : EGraph n) (s : State n) (r w : Fin n)
    (hpos : 0 < mu s) :
    (Capacity.saturatedCount (anchorList g s r)
      (capacityAssignment g s r w (D2.D (mu s))) (D2.D (mu s)))^3 ≤ mu s := by
  have hz := Capacity.greedy_saturated_bound (fun u z => decide (Incidence g s r w u z))
    (anchorList g s r) (originList s w) (D2.D (mu s)) ((finRange_nodup n).filter _)
  apply saturated_cube_bound _ _ _ hpos
  · exact (D2.cubeCeil_spec ((mu s)^2)).1
  · exact Nat.le_trans hz (originList_length s w)

end Exec
end SmallDiameterColoring
