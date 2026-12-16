import SmallDiameterColoring.C65GainController18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 Survival Persistence
open SmallDiameterColoring.C65.Geometry17

abbrev Ready18 {n : Nat} (I : Instance n) (seeds : List (Fin n))
    (paths : Finset (Route n)) (rho : ℚ) (q : Nat) :=
  Controller18.Ready18 (shadowGraph I) (encodedState I) seeds paths rho q

def Invariant18 {n : Nat} (I : Instance n) (seeds : List (Fin n))
    (guess : Coloring n) (J : Instance n) : Prop :=
  (∀u,J.dom u⊆(samplePin I seeds guess).dom u) ∧ J.forbidden=I.forbidden ∧ Closed J

theorem measure_mono18 {n : Nat} (I J : Instance n) (sub : ∀u,J.dom u⊆I.dom u) :
    (ternarySet J).card≤(ternarySet I).card := by
  apply Finset.card_le_card
  intro u hu
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  apply Finset.Subset.antisymm (Finset.subset_univ _)
  rw [←(Finset.mem_filter.mp hu).2]
  exact sub u

theorem short_invariant18 {n : Nat} (I J : Instance n) (seeds : List (Fin n))
    (guess : Coloring n) (inv : Invariant18 I seeds guess J) (v : Fin n) (c : Color) :
    Invariant18 I seeds guess (shortChild J v c) := by
  refine ⟨fun u => (((close_spec _).2.2.1 u).trans (restrict_dom_subset J _ u)).trans (inv.1 u),?_,(close_spec _).1⟩
  exact (close_spec _).2.2.2.1.trans inv.2.1

theorem long_invariant18 {n : Nat} (I J : Instance n) (seeds : List (Fin n))
    (guess : Coloring n) (inv : Invariant18 I seeds guess J) (v : Fin n) (c : Color) :
    Invariant18 I seeds guess (child J v c) :=
  ⟨fun u => (child_dom_subset J v c u).trans (inv.1 u),
    (child_tables J v c).trans inv.2.1,(close_spec _).1⟩

theorem select_progress18 {n : Nat} (I J : Instance n)
    (seeds : List (Fin n)) (guess : Coloring n) (paths : Finset (Route n)) (rho : ℚ) (q : Nat)
    (ready : Ready18 I seeds paths rho q) (inv : Invariant18 I seeds guess J)
    (hr : rejected J=false) (he : exit18 I J=false) :
    ∃v c,select18 I J paths=some (v,c) ∧ J.dom v=Finset.univ ∧
      (ternarySet (shortChild J v c)).card+1≤(ternarySet J).card ∧
      (rejected (child J v c)=false →
        q≤6144*((ternarySet J).card-(ternarySet (child J v c)).card)) := by
  have small : 8192*(activeSet (encodedState I)\activeSet (encodedState J)).card≤(ternarySet I).card := by
    simpa only [exit18,decide_eq_false_iff_not,not_lt,lost18,encoded_active] using he
  obtain ⟨v,choice,full,cover,short,long⟩ := concrete_phase_progress I J seeds guess
    inv.1 inv.2.1 inv.2.2 (not_rejected_nonempty J hr)
    (by simpa only [encodedState_measure] using ready.measure_pos)
    paths ready.subset ready.marked rho ready.density_pos q
    (by simpa only [encodedState_measure] using ready.margin)
    (by simpa only [encodedState_measure] using ready.mass)
    (by simpa only [encodedState_measure] using ready.cap) small
  refine ⟨v,chooseColor J v (currentTargets (liveFamily paths Route.v Route.w (activeSet (encodedState J))) (encodedState J) v),?_,
    (encodedState_ternary J v).mp full,short,long⟩
  simp only [select18,←encoded_active,choice]
  rfl

inductive Certified18 {n : Nat} (I : Instance n) (seeds : List (Fin n))
    (guess : Coloring n) (paths : Finset (Route n)) (q : Nat) : PhaseTree18 n → Prop where
  | rejected (J : Instance n) : Invariant18 I seeds guess J → rejected J=true →
      Certified18 I seeds guess paths q (.rejected J)
  | exit (J : Instance n) : Invariant18 I seeds guess J → rejected J=false → exit18 I J=true →
      Certified18 I seeds guess paths q (.exit J)
  | step (J : Instance n) (v : Fin n) (c : Color) (l r : PhaseTree18 n) :
      Invariant18 I seeds guess J → rejected J=false → exit18 I J=false →
      select18 I J paths=some (v,c) → J.dom v=Finset.univ →
      l.state=shortChild J v c → r.state=child J v c →
      (ternarySet (shortChild J v c)).card+1≤(ternarySet J).card →
      (rejected (child J v c)=false → q≤6144*((ternarySet J).card-(ternarySet (child J v c)).card)) →
      Certified18 I seeds guess paths q l → Certified18 I seeds guess paths q r →
      Certified18 I seeds guess paths q (.step J v c l r)

theorem grow_certified18 {n : Nat} (I : Instance n)
    (seeds : List (Fin n)) (guess : Coloring n) (paths : Finset (Route n)) (rho : ℚ) (q : Nat)
    (ready : Ready18 I seeds paths rho q) (fuel : Nat) :
    ∀J,Invariant18 I seeds guess J → (rejected J=false → (ternarySet J).card<fuel) →
      Certified18 I seeds guess paths q (grow18 I paths fuel J) := by
  induction fuel with
  | zero =>
    intro J inv enough
    by_cases hr : rejected J=true
    · simpa only [grow18,hr,↓reduceIte] using Certified18.rejected J inv hr
    · have hf : rejected J=false := Bool.eq_false_iff.mpr hr
      have := enough hf
      omega
  | succ k ih =>
    intro J inv enough
    by_cases hr : rejected J=true
    · simpa only [grow18,hr,↓reduceIte] using Certified18.rejected J inv hr
    have hf : rejected J=false := Bool.eq_false_iff.mpr hr
    by_cases he : exit18 I J=true
    · simpa only [grow18,hf,he,↓reduceIte] using Certified18.exit J inv hf he
    have hef : exit18 I J=false := Bool.eq_false_iff.mpr he
    obtain ⟨v,c,choice,full,short,long⟩ := select_progress18 I J seeds guess paths rho q ready inv hf hef
    have left := ih _ (short_invariant18 I J seeds guess inv v c) (by intro _; have := enough hf; omega)
    have right := ih _ (long_invariant18 I J seeds guess inv v c) (by
      intro survives
      have drop := long survives
      have pos := ready.progress_pos
      have bound := enough hf
      omega)
    have cert := Certified18.step J v c _ _ inv hf hef choice full
      (grow_state18 I paths k _) (grow_state18 I paths k _) short long left right
    simpa only [grow18,hf,hef,choice,↓reduceIte] using cert

end SmallDiameterColoring.D3C65.Gain.Phase18
