import SmallDiameterColoring.C65GainCoverage18
import SmallDiameterColoring.C65TreeCounting18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 Survival Persistence
open SmallDiameterColoring.C65.Geometry17

theorem encoded_reject18 {n : Nat} (I : Instance n) : reject (encodedState I)=rejected I := by
  apply Bool.eq_iff_iff.mpr
  rw [reject_iff]
  simp only [rejected,decide_eq_true_eq,HasEmpty,encodedState_sem]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,Finset.eq_empty_iff_forall_not_mem.mpr hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,Finset.eq_empty_iff_forall_not_mem.mp hu⟩

theorem child_progress18 {n : Nat} (I : Instance n) (v : Fin n) (c : Color)
    (full : I.dom v=Finset.univ) :
    (ternarySet (child I v c)).card+1≤(ternarySet I).card := by
  have sub : ternarySet (child I v c)⊆ternarySet I := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    rw [←(Finset.mem_filter.mp hu).2]
    exact child_dom_subset I v c u
  have lost : v∉ternarySet (child I v c) := by
    intro hv
    have bound := Finset.card_le_card
      (((close_spec (pin I v c)).2.2.1 v).trans (pin_dom_subset_singleton I v c))
    change ((child I v c).dom v).card≤({c}:Finset Color).card at bound
    rw [(Finset.mem_filter.mp hv).2] at bound
    norm_num [Fintype.card_fin] at bound
  have strict : ternarySet (child I v c) ⊂ ternarySet I :=
    Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
      intro eq
      exact lost (eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,full⟩)⟩
  exact Finset.card_lt_card strict

-- Only the shape and encoded labels are mapped; no ordinary colouring semantics.
def encodeTree18 {n : Nat} : PhaseTree18 n → Controller18.PhaseTree18 n
  | .rejected I => .rejected (encodedState I)
  | .exit I => .exit (encodedState I)
  | .step I v c l r => .step (encodedState I) v c (encodeTree18 l) (encodeTree18 r)

theorem encodeTree_state18 {n : Nat} (t : PhaseTree18 n) :
    (encodeTree18 t).state=encodedState t.state := by cases t <;> rfl

theorem encodeTree_addresses18 {n : Nat} (t : PhaseTree18 n) :
    (encodeTree18 t).addresses=t.addresses := by
  induction t with
  | rejected I => rfl
  | exit I => rfl
  | step I v c l r ihl ihr => simp only [encodeTree18,Controller18.PhaseTree18.addresses,PhaseTree18.addresses,ihl,ihr]

theorem Certified18.encoded_progress {n : Nat} {I : Instance n} {seeds : List (Fin n)}
    {guess : Coloring n} {paths : Finset (Route n)} {q : Nat} {t : PhaseTree18 n}
    (cert : Certified18 I seeds guess paths q t) :
    Controller18.ProgressTree18 q (encodeTree18 t) := by
  induction cert with
  | rejected J inv hr => exact .rejected _
  | exit J inv hr he => exact .exit _
  | step J v c l r inv hr he sel full le re short long lc rc ihl ihr =>
    apply Controller18.ProgressTree18.step _ _ _ _ _ ihl ihr
    · simpa only [encodeTree_state18,le,encodedState_measure] using short
    · simpa only [encodeTree_state18,re,encodedState_measure] using child_progress18 J v c full
    · simpa only [encodeTree_state18,re,encodedState_measure,encoded_reject18] using long

theorem Certified18.encoded_rejectLeaves {n : Nat} {I : Instance n} {seeds : List (Fin n)}
    {guess : Coloring n} {paths : Finset (Route n)} {q : Nat} {t : PhaseTree18 n}
    (cert : Certified18 I seeds guess paths q t) :
    Controller18.RejectLeaves18 (encodeTree18 t) := by
  induction cert with
  | rejected J inv hr => trivial
  | exit J inv hr he => trivial
  | step J v c l r inv hr he sel full le re short long lc rc ihl ihr =>
    exact ⟨by simpa only [encoded_reject18] using hr,ihl,ihr⟩

theorem Certified18.trace_bound {n : Nat} {I : Instance n} {seeds : List (Fin n)}
    {guess : Coloring n} {paths : Finset (Route n)} {q : Nat} {t : PhaseTree18 n}
    (cert : Certified18 I seeds guess paths q t) (hq : 0<q) :
    t.addresses.length≤((ternarySet t.state).card+2)^(6144*(ternarySet t.state).card/q+3) := by
  have bound := Controller18.actual_tree_trace_bound18 hq cert.encoded_progress cert.encoded_rejectLeaves
  simpa only [encodeTree_addresses18,encodeTree_state18,encodedState_measure] using bound

end SmallDiameterColoring.D3C65.Gain.Phase18
