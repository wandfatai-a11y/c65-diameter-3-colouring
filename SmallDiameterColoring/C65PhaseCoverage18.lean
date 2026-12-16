import SmallDiameterColoring.C65PhaseCertified18

namespace SmallDiameterColoring.D3C65.Controller18
open Exec D3 Survival Persistence Collective Macro
open SmallDiameterColoring.C65.Geometry17

/-- Pinning a ternary pivot loses it even if propagation subsequently rejects. -/
theorem child_mu_drop18 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color)
    (full : Ternary s v) : mu (child G s v c)+1≤mu s := by
  have hb : mu (child G s v c)+(List.finRange n).countP (fun u => decide (u=v))≤mu s := by
    apply count_disjoint
    · intro u hu hx
      exact decide_eq_true (fun a => child_restricts G s v c u a ((of_decide_eq_true hx : Ternary _ u) a))
    · intro u hu hx
      exact decide_eq_true ((of_decide_eq_true hx : u=v) ▸ full)
    · intro u hu hx
      have eq : u=v := of_decide_eq_true hx.2
      subst u
      have ht : Ternary (child G s v c) v := of_decide_eq_true hx.1
      have only : ∀a : Color, a=c := fun a =>
        ((assigned_sem s v v c a).mp ((saturate_spec G (assigned s v c)).2.1 v a (ht a))).2 rfl
      have h0 := only 0
      have h1 := only 1
      have bad : (0 : Color)=1 := h0.trans h1.symm
      exact (by decide : (0 : Color)≠1) bad
  have positive : 0<(List.finRange n).countP (fun u => decide (u=v)) :=
    List.countP_pos_iff.mpr ⟨v,List.mem_ofFn.mpr ⟨v,rfl⟩,by simp⟩
  omega

theorem Certified18.root_invariant {n : Nat} {G : EGraph n} {initial : State n}
    {seeds : List (Fin n)} {guess : Coloring n} {paths : Finset (Route n)} {q : Nat}
    {t : PhaseTree18 n} (cert : Certified18 G initial seeds guess paths q t) :
    Invariant18 G initial seeds guess t.state := by
  cases cert with
  | rejected s inv hr => exact inv
  | exit s inv hr he => exact inv
  | step s v c l r inv hr he sel full le re short long lc rc => exact inv

theorem Certified18.coverage {n : Nat} {G : EGraph n} {initial : State n}
    {seeds : List (Fin n)} {guess : Coloring n} {paths : Finset (Route n)} {q : Nat}
    {t : PhaseTree18 n} (cert : Certified18 G initial seeds guess paths q t) (f : Coloring n) :
    Valid G.graph (sem t.state) f ↔ ∃s∈t.exits, Valid G.graph (sem s) f := by
  induction cert with
  | rejected s inv hr =>
    have impossible : ¬Valid G.graph (sem s) f := fun h => reject_sound G s hr ⟨f,h⟩
    simpa only [PhaseTree18.state,PhaseTree18.exits,List.not_mem_nil,false_and,exists_false] using
      (iff_false_intro impossible)
  | exit s inv hr he => simp only [PhaseTree18.state,PhaseTree18.exits,List.mem_singleton,exists_eq_left]
  | step s v c l r inv hr he sel full le re short long lc rc ihl ihr =>
    change Valid G.graph (sem s) f ↔ ∃u∈l.exits++r.exits,Valid G.graph (sem u) f
    rw [b2_coverage G s v c f,←le,←re,ihl,ihr]
    simp only [List.mem_append,or_and_right,exists_or]

theorem Certified18.exit_spec {n : Nat} {G : EGraph n} {initial : State n}
    {seeds : List (Fin n)} {guess : Coloring n} {paths : Finset (Route n)} {q : Nat}
    {t : PhaseTree18 n} (cert : Certified18 G initial seeds guess paths q t) :
    ∀s∈t.exits, Invariant18 G initial seeds guess s ∧ reject s=false ∧
      mu initial <8192*lost18 initial s := by
  induction cert with
  | rejected s inv hr => simp only [PhaseTree18.exits,List.not_mem_nil,false_implies,forall_const]
  | exit s inv hr he =>
    intro u hu
    have eq : u=s := List.mem_singleton.mp hu
    subst u
    exact ⟨inv,hr,of_decide_eq_true he⟩
  | step s v c l r inv hr he sel full le re short long lc rc ihl ihr =>
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact ihl u h
    · exact ihr u h

theorem pin_invariant18 {n : Nat} (G : EGraph n) (initial : State n)
    (seeds : List (Fin n)) (guess : Coloring n) :
    Invariant18 G initial seeds guess (pinChild G initial seeds guess) :=
  ⟨(saturate_spec G _).2.1,(saturate_spec G _).1⟩

/-- A complete deterministic macro-phase for a single actual seed assignment. -/
def phase18 {n : Nat} (G : EGraph n) (initial : State n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) (guess : Coloring n) : PhaseTree18 n :=
  grow18 G initial paths (mu initial+1) (pinChild G initial seeds guess)

theorem phase_certified18 {n : Nat} (G : EGraph n) (initial : State n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) (rho : ℚ) (q : Nat)
    (ready : Ready18 G initial seeds paths rho q) (guess : Coloring n) :
    Certified18 G initial seeds guess paths q (phase18 G initial seeds paths guess) := by
  apply grow_certified18 G initial seeds guess paths rho q ready _ _ (pin_invariant18 G initial seeds guess)
  intro _
  have bound := D2.mu_mono initial (pinChild G initial seeds guess) (pinChild_restricts G initial seeds guess)
  omega

/-- Only assignments on the physical sample are generated. Rejected attempts remain in the forest. -/
def forest18 {n : Nat} (G : EGraph n) (initial : State n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) : List (PhaseTree18 n) :=
  (Sampling.colorings seeds).map (phase18 G initial seeds paths)

theorem forest_length18 {n : Nat} (G : EGraph n) (initial : State n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) :
    (forest18 G initial seeds paths).length=3^seeds.length := by
  simp only [forest18,List.length_map,Sampling.colorings_length]

theorem forest_coverage18 {n : Nat} (G : EGraph n) (initial : State n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) (rho : ℚ) (q : Nat)
    (ready : Ready18 G initial seeds paths rho q) (f : Coloring n) :
    Valid G.graph (sem initial) f ↔
      ∃t∈forest18 G initial seeds paths, ∃s∈t.exits,Valid G.graph (sem s) f := by
  constructor
  · intro valid
    obtain ⟨guess,hg,agree⟩ := Sampling.colorings_complete seeds f
    have pinned := (pinChild_valid G initial seeds guess f).mpr ⟨valid,fun v hv => (agree v hv).symm⟩
    have cert := phase_certified18 G initial seeds paths rho q ready guess
    have root : (phase18 G initial seeds paths guess).state=pinChild G initial seeds guess :=
      grow_state18 G initial paths _ _
    refine ⟨phase18 G initial seeds paths guess,List.mem_map.mpr ⟨guess,hg,rfl⟩,?_⟩
    exact (cert.coverage f).mp (root ▸ pinned)
  · rintro ⟨t,ht,s,hs,valid⟩
    obtain ⟨guess,hg,eq⟩ := List.mem_map.mp ht
    subst t
    have cert := phase_certified18 G initial seeds paths rho q ready guess
    have pinned := (cert.coverage f).mpr ⟨s,hs,valid⟩
    have root := grow_state18 G initial paths (mu initial+1) (pinChild G initial seeds guess)
    change Valid G.graph (sem (grow18 G initial paths (mu initial+1) (pinChild G initial seeds guess)).state) f at pinned
    rw [root] at pinned
    exact ((pinChild_valid G initial seeds guess f).mp pinned).1

end SmallDiameterColoring.D3C65.Controller18
