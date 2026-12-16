import SmallDiameterColoring.C65PhaseTree18

namespace SmallDiameterColoring.D3C65.Controller18
open Exec D3 Survival Persistence Collective Macro
open SmallDiameterColoring.C65.Geometry17
open scoped BigOperators

/-- Fixed data obtained from the actual deterministic sample, not a per-node oracle. -/
structure Ready18 {n : Nat} (G : EGraph n) (initial : State n)
    (seeds : List (Fin n)) (paths : Finset (Route n)) (rho : ℚ) (q : Nat) : Prop where
  measure_pos : 0 < mu initial
  density_pos : 0 < rho
  progress_pos : 0 < q
  subset : ∀r∈paths, r∈selectedPaths G initial
  marked : ∀r∈paths, ∃x∈seeds, G.graph.Adj x r.a
  margin : (q:ℚ) ≤ 16*(mu initial:ℚ)*rho
  mass : (mu initial:ℚ)^2*rho/32 ≤ ∑r∈paths, routeWeight G initial r
  cap : ∀u, endpointLoad17 paths (routeWeight G initial) Route.v Route.w u ≤ 64*(mu initial:ℚ)*rho

def Invariant18 {n : Nat} (G : EGraph n) (initial : State n)
    (seeds : List (Fin n)) (guess : Coloring n) (current : State n) : Prop :=
  Restricts (sem current) (sem (pin initial seeds guess)) ∧ Saturated G current

theorem select_progress18 {n : Nat} (G : EGraph n) (initial current : State n)
    (seeds : List (Fin n)) (guess : Coloring n) (paths : Finset (Route n)) (rho : ℚ) (q : Nat)
    (ready : Ready18 G initial seeds paths rho q)
    (inv : Invariant18 G initial seeds guess current)
    (hr : reject current=false) (he : exit18 initial current=false) :
    ∃v c, select18 G initial current paths=some (v,c) ∧ Ternary current v ∧
      mu (shortChild G current v c)+1≤mu current ∧
      (reject (child G current v c)=false → q≤6144*(mu current-mu (child G current v c))) := by
  have small : 8192*(activeSet initial\activeSet current).card≤mu initial := by
    simpa only [exit18,decide_eq_false_iff_not,not_lt,lost18] using he
  obtain ⟨v,choice,full,cover,short,long⟩ := concrete_phase_progress G initial current seeds guess
    inv.1 inv.2 hr ready.measure_pos paths ready.subset ready.marked rho ready.density_pos q
    ready.margin ready.mass ready.cap small
  refine ⟨v,chooseColor G current v (currentTargets (liveFamily paths Route.v Route.w (activeSet current)) current v),?_,full,short,long⟩
  simp only [select18,choice]
  rfl

/-- Certification of the complete attempted binary tree. No branch is pruned by satisfiability. -/
inductive Certified18 {n : Nat} (G : EGraph n) (initial : State n) (seeds : List (Fin n))
    (guess : Coloring n) (paths : Finset (Route n)) (q : Nat) : PhaseTree18 n → Prop where
  | rejected (s : State n) : Invariant18 G initial seeds guess s → reject s=true →
      Certified18 G initial seeds guess paths q (.rejected s)
  | exit (s : State n) : Invariant18 G initial seeds guess s → reject s=false → exit18 initial s=true →
      Certified18 G initial seeds guess paths q (.exit s)
  | step (s : State n) (v : Fin n) (c : Color) (l r : PhaseTree18 n) :
      Invariant18 G initial seeds guess s → reject s=false → exit18 initial s=false →
      select18 G initial s paths=some (v,c) → Ternary s v →
      l.state=shortChild G s v c → r.state=child G s v c →
      mu (shortChild G s v c)+1≤mu s →
      (reject (child G s v c)=false → q≤6144*(mu s-mu (child G s v c))) →
      Certified18 G initial seeds guess paths q l → Certified18 G initial seeds guess paths q r →
      Certified18 G initial seeds guess paths q (.step s v c l r)

theorem grow_certified18 {n : Nat} (G : EGraph n) (initial : State n)
    (seeds : List (Fin n)) (guess : Coloring n) (paths : Finset (Route n)) (rho : ℚ) (q : Nat)
    (ready : Ready18 G initial seeds paths rho q) (fuel : Nat) :
    ∀current, Invariant18 G initial seeds guess current →
      (reject current=false → mu current<fuel) →
      Certified18 G initial seeds guess paths q (grow18 G initial paths fuel current) := by
  induction fuel with
  | zero =>
    intro current inv enough
    by_cases hr : reject current=true
    · simpa only [grow18,hr,↓reduceIte] using Certified18.rejected current inv hr
    · have hf : reject current=false := Bool.eq_false_iff.mpr hr
      have := enough hf
      omega
  | succ k ih =>
    intro current inv enough
    by_cases hr : reject current=true
    · simpa only [grow18,hr,↓reduceIte] using Certified18.rejected current inv hr
    have hf : reject current=false := Bool.eq_false_iff.mpr hr
    by_cases he : exit18 initial current=true
    · simpa only [grow18,hf,he,↓reduceIte] using Certified18.exit current inv hf he
    have hef : exit18 initial current=false := Bool.eq_false_iff.mpr he
    obtain ⟨v,c,choice,full,short,long⟩ := select_progress18 G initial current seeds guess paths rho q ready inv hf hef
    have shortInv : Invariant18 G initial seeds guess (shortChild G current v c) :=
      ⟨fun u a h => inv.1 u a (short_restricts G current v c u a h),
       (saturate_spec G (excluded current v c)).1⟩
    have longInv : Invariant18 G initial seeds guess (child G current v c) :=
      ⟨fun u a h => inv.1 u a (child_restricts G current v c u a h),
       (saturate_spec G (assigned current v c)).1⟩
    have left := ih _ shortInv (by intro _; have := enough hf; omega)
    have right := ih _ longInv (by
      intro hsurvives
      have drop := long hsurvives
      have positive := ready.progress_pos
      have bound := enough hf
      omega)
    have cert := Certified18.step current v c _ _ inv hf hef choice full
      (grow_state18 G initial paths k _) (grow_state18 G initial paths k _) short long left right
    simpa only [grow18,hf,hef,choice,↓reduceIte] using cert

end SmallDiameterColoring.D3C65.Controller18
