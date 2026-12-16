import SmallDiameterColoring.StateCostExecution
import SmallDiameterColoring.AffineSampling

namespace SmallDiameterColoring
namespace Costed

theorem executeC_invariant_potential (node : State → Run (Decision State Answer))
    (I : State → Prop) (V : State → ℝ) (P : ℝ) (hP : 1 ≤ P)
    (hV : ∀ s, I s → 1 ≤ V s)
    (closed : ∀ s, I s → ∀ children, (node s).1 = .split children → ∀ t ∈ children, I t)
    (budget : ∀ s, I s → match (node s).1 with
      | .done _ => ((node s).2+1 : Nat) ≤ P*V s
      | .split children => ((node s).2+2*children.length+2 : Nat)+
          P*(children.map V).sum ≤ P*V s)
    (fuel : Nat) (s : State) (hs : I s) : ((executeC node fuel s).2 : ℝ) ≤ P*V s := by
  induction fuel generalizing s with
  | zero =>
    simp only [executeC,Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hP (hV s hs)
  | succ fuel ih =>
    have hb := budget s hs
    simp only [executeC]
    cases he : (node s).1 with
    | done answer => simpa only [he] using hb
    | split children =>
      simp only [he] at hb
      have hlist := findSomeM_sum_bound (executeC node fuel) children
      have hcast : ((findSomeM (executeC node fuel) children).2 : ℝ) ≤
          (children.map (fun child => ((executeC node fuel child).2 : ℝ))).sum+
            (2 : ℝ)*children.length+1 := by
        have hh := Nat.cast_le (α := ℝ).mpr hlist
        simpa [Function.comp_def] using hh
      have hsum : (children.map (fun child => ((executeC node fuel child).2 : ℝ))).sum ≤
          P*(children.map V).sum := by
        rw [← Recurrence.scale_sum]
        apply List.sum_le_sum
        intro child hc
        exact ih child (closed s hs children he child hc)
      push_cast at hb ⊢
      linarith

end Costed
namespace Exec

theorem saturate_sublist {n : Nat} (g : EGraph n) (s : State n) : (saturate g s).Sublist s := by
  rw [saturate]
  split
  · exact List.Sublist.refl _
  · rename_i t ht
    exact (saturate_sublist g (erase s t.2.2 t.2.1)).trans List.filter_sublist
termination_by s.length
decreasing_by exact erase_decreases _ _ _ (pick_some _ _ _ ‹pick _ _ = some _›).2.2

theorem child_sublist {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    (child g s v c).Sublist s := (saturate_sublist g _).trans List.filter_sublist

theorem shortChild_sublist {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    (shortChild g s v c).Sublist s := (saturate_sublist g _).trans List.filter_sublist

theorem pinChild_sublist {n : Nat} (g : EGraph n) (s : State n) (vs : List (Fin n)) (f : Coloring n) :
    (pinChild g s vs f).Sublist s := (saturate_sublist g _).trans List.filter_sublist

theorem atoms_nodup (n : Nat) : (atoms n).Nodup :=
  Sampling.pairs_nodup _ _ (finRange_nodup n) (finRange_nodup 3)

theorem encode_nodup {n : Nat} (b : Fin n → Color → Bool) : (encode b).Nodup :=
  (atoms_nodup n).filter _

theorem saturate_of_saturated {n : Nat} (g : EGraph n) (s : State n) (hs : Saturated g s) :
    saturate g s=s := by
  rw [saturate]
  split
  · rfl
  · rename_i t ht
    exact False.elim (hs t (pick_some g s t ht))

structure Admissible {n : Nat} (g : EGraph n) (initial : Nat) (s : State n) : Prop where
  size : s.length ≤ 3*n
  unique : s.Nodup
  saturated : Saturated g s
  nonempty : reject s = false
  measure : mu s ≤ initial

theorem normalization_admissible {n : Nat} (g : EGraph n) (s t : State n)
    (hl : s.length ≤ 3*n) (hn : s.Nodup) (he : (normalizeC g s).1 = some t) :
    Admissible g (mu t) t := by
  have hs := normalizeC_spec g s
  rw [he] at hs
  have ht : t = saturate g s := by
    simp only [normalizeC,saturateC_result] at he
    split at he
    · contradiction
    · exact (Option.some.inj he).symm
  subst t
  exact ⟨Nat.le_trans (saturate_spec g s).2.2.1 hl,(saturate_sublist g s).nodup hn,
    hs.1,hs.2.1,Nat.le_refl _⟩

end Exec
namespace Sampling

theorem branch_admissible {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (initial p : Nat) (hp : 0 < p) (hs : Exec.Admissible g initial s)
    (hm : 0 < Exec.mu s) (t : Exec.State n) (ht : t ∈ branches g s initial p hp) :
    Exec.Admissible g initial t := by
  have hdec := branches_decrease g s initial p hp hm t ht
  have make : ∀ u : Exec.State n, u.Sublist s → Exec.Saturated g u → Exec.reject u = false →
      Exec.mu u < Exec.mu s → Exec.Admissible g initial u := by
    intro u hsub hsat hrej hmu
    exact ⟨Nat.le_trans hsub.length_le hs.size,hsub.nodup hs.unique,hsat,hrej,
      Nat.le_trans (Nat.le_of_lt hmu) hs.measure⟩
  unfold branches at ht
  split at ht
  · obtain ⟨⟨c,u⟩,hu,he⟩ := List.mem_map.mp ht
    change u=t at he
    subst t
    obtain ⟨_,hr,rfl⟩ := (Exec.mem_b1Children g s _ c u).mp hu
    exact make _ (Exec.child_sublist g s _ _) (Exec.saturate_spec g _).1 hr hdec
  · split at ht
    · have hh := List.mem_filter.mp ht
      have hr : Exec.reject t = false := by simpa using hh.2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh.1 with rfl | rfl
      · exact make _ (Exec.shortChild_sublist g s _ _) (Exec.saturate_spec g _).1 hr hdec
      · exact make _ (Exec.child_sublist g s _ _) (Exec.saturate_spec g _).1 hr hdec
    · have hh := List.mem_filter.mp ht
      have hr : Exec.reject t = false := (candidate_progress g s t _ ht).1
      obtain ⟨vs,hvs,ht⟩ := List.mem_flatMap.mp hh.1
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
      exact make _ (Exec.pinChild_sublist g s _ _) (Exec.saturate_spec g _).1 hr hdec

attribute [local irreducible] compositionM0 certifiedModuli

theorem integratedDecision_closed {n : Nat} (g : Exec.EGraph n) (initial : Nat) (s : Exec.State n)
    (hs : Exec.Admissible g initial s) (children : List (Exec.State n))
    (he : integratedDecision g initial s = .split children) :
    ∀ t ∈ children, Exec.Admissible g initial t := by
  simp only [integratedDecision,Exec.saturate_of_saturated g s hs.saturated,
    hs.nonempty,Bool.false_eq_true,ite_false] at he
  by_cases hz : Exec.mu s=0
  · simp only [hz,ite_true] at he
    contradiction
  · simp only [hz,ite_false] at he
    by_cases hsmall : Exec.mu s≤D2.smallCutoff initial compositionM0
    · simp only [hsmall,ite_true] at he
      contradiction
    · simp only [hsmall,ite_false] at he
      have hchildren := Costed.Decision.split.inj he
      rw [← hchildren]
      intro t ht
      exact branch_admissible g s initial (1+certifiedModuli (Exec.mu s)) (by omega) hs (by omega) t ht

inductive SearchReachable {n : Nat} (g : Exec.EGraph n) (initial : Nat) (root : Exec.State n) :
    Exec.State n → Prop where
  | start : SearchReachable g initial root root
  | child {s t} (previous : SearchReachable g initial root s)
      (children : List (Exec.State n)) (step : integratedDecision g initial s = .split children)
      (member : t ∈ children) : SearchReachable g initial root t

theorem search_reachable_admissible {n : Nat} (g : Exec.EGraph n) (initial : Nat)
    (root s : Exec.State n) (hr : Exec.Admissible g initial root)
    (reach : SearchReachable g initial root s) : Exec.Admissible g initial s := by
  induction reach with
  | start => exact hr
  | child previous children step member ih =>
    exact integratedDecision_closed g initial _ ih children step _ member

end Sampling
end SmallDiameterColoring
