import SmallDiameterColoring.C65GainGlobalBound18

namespace SmallDiameterColoring.D3C65.Gain.Solver18
open Exec D3 Parameters18 Phase18 Analysis18
open SmallDiameterColoring.D3C65.Analysis

abbrev Observed18 (p : Problem18) := Option (Coloring p.vertices) × Nat

-- Every visited source callback is run. A rejected child's one rejection event
-- is prepaid at its parent, rather than being charged a second time here.
def scanObserved18 (run : (p : Problem18) → Observed18 p) (p : Problem18) :
    List (Branch18 p) → Observed18 p
  | [] => (none,0)
  | b::bs =>
    let current := run b.child
    let charge := if rejected b.child.data then 0 else current.2
    match current.1 with
    | some f => (some (b.lift f),charge)
    | none =>
      let tail := scanObserved18 run p bs
      (tail.1,charge+tail.2)

def observedFuel18 : (fuel : Nat) → (p : Problem18) → Observed18 p
  | 0,p => (leaf18 p.data,1+3^p.measure)
  | k+1,p => if rejected p.data then (none,1) else
      match expansion18 p with
      | none => (leaf18 p.data,1+3^p.measure)
      | some bs =>
        let children := scanObserved18 (observedFuel18 k) p bs
        (children.1,directEvents18 p+children.2)

theorem scan_observed_value18 (run : (p : Problem18) → Observed18 p)
    (p : Problem18) (bs : List (Branch18 p)) :
    (scanObserved18 run p bs).1=bs.findSome? (fun b => (run b.child).1.map b.lift) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases h : (run b.child).1 with
    | none => simpa [scanObserved18,h,List.findSome?_cons] using ih
    | some f => simp [scanObserved18,h,List.findSome?_cons]

theorem scan_observed_count18 (run : (p : Problem18) → Observed18 p)
    (p : Problem18) (bs : List (Branch18 p)) :
    (scanObserved18 run p bs).2≤((liveBranches18 bs).map fun b => (run b.child).2).sum := by
  induction bs with
  | nil => simp [scanObserved18,liveBranches18]
  | cons b bs ih =>
    cases hr : rejected b.child.data <;> cases h : (run b.child).1 with
    | none => simpa [scanObserved18,liveBranches18,hr,h] using Nat.add_le_add_left ih (if rejected b.child.data then 0 else (run b.child).2)
    | some f => simp [scanObserved18,liveBranches18,hr,h]

theorem observed_source_value18 (fuel : Nat) (p : Problem18) :
    (observedFuel18 fuel p).1=solveFuel18 fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold observedFuel18 solveFuel18
    split
    · rfl
    · cases exp : expansion18 p with
      | none => rfl
      | some bs =>
        rw [scan_observed_value18]
        congr 1
        funext b
        rw [ih]

theorem observed_complete_envelope18 (fuel : Nat) (p : Problem18) :
    (observedFuel18 fuel p).2≤eventWork18 fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold observedFuel18 eventWork18
    split
    · exact le_refl _
    · cases exp : expansion18 p with
      | none => exact le_refl _
      | some bs =>
        have bound := scan_observed_count18 (observedFuel18 k) p bs
        have points := List.sum_le_sum (l:=liveBranches18 bs) (fun b _ => ih b.child)
        exact Nat.add_le_add_left (bound.trans points) (directEvents18 p)

-- Actual expansion and adequate parent fuel imply positive callback fuel.
-- Thus rejected callbacks use their immediate rejection clause, not leaf18.
theorem expansion_callback_fuel_positive18 (p : Problem18) (bs : List (Branch18 p))
    (computed : expansion18 p=some bs) (k : Nat) (enough : p.measure<k+1) : 0<k := by
  have large : largeCheck18 p.measure=true := by
    unfold expansion18 at computed
    split at computed
    · assumption
    · simp at computed
  have positive := (quantitative18 p.measure large).positive
  omega

theorem rejected_callback_prepaid18 (p : Problem18) (bs : List (Branch18 p))
    (computed : expansion18 p=some bs) (k : Nat) (enough : p.measure<k+1)
    (b : Branch18 p) (rejectedChild : rejected b.child.data=true) :
    0<k ∧ solveFuel18 k b.child=none ∧ observedFuel18 k b.child=(none,1) := by
  have positive := expansion_callback_fuel_positive18 p bs computed k enough
  refine ⟨positive,?_,?_⟩
  · cases k with
    | zero => omega
    | succ j => simp only [solveFuel18,rejectedChild,↓reduceIte]
  · cases k with
    | zero => omega
    | succ j => simp only [observedFuel18,rejectedChild,↓reduceIte]

theorem preliminary_prepaid_capacity18 (p : Problem18) (r : Rule18 p.vertices) :
    ((preliminaryBranches18 p r).filter (fun b => rejected b.child.data)).length≤32 := by
  exact (List.length_filter_le _ _).trans ((preliminary_raw_length18 p r).trans (by decide))

def articleObserved18 {n : Nat} (I : Instance n) : Option (Coloring n) × Nat :=
  let J := close I
  let result := observedFuel18 ((ternarySet J).card+1) ⟨n,J⟩
  (result.1,1+result.2)

theorem article_observed_value18 {n : Nat} (I : Instance n) :
    (articleObserved18 I).1=articleSolve18 I :=
  observed_source_value18 ((ternarySet (close I)).card+1) ⟨n,close I⟩

theorem article_observed_event_bound18 :
    ∃K : ℝ,0<K ∧ ∀{nv : Nat} (I : Instance nv),
      DiameterAtMostThree (strongShadow I) →
      ((articleObserved18 I).2:ℝ)≤K*((nv:ℝ)+1)*weight globalExponent18 (articleMeasure18 I) := by
  obtain ⟨K,kp,bound⟩ := article_vertex_event_bound18
  refine ⟨K,kp,?_⟩
  intro nv I hd
  have actual : (articleObserved18 I).2≤articleEvents18 I :=
    Nat.add_le_add_left (observed_complete_envelope18 _ _) 1
  have cast : ((articleObserved18 I).2:ℝ)≤(articleEvents18 I:ℝ) := by exact_mod_cast actual
  exact cast.trans (bound I hd)


-- All source callback candidates are included, even those not reached after
-- early success. Rejected children are included, unlike liveBranches18.
inductive Called18 (initial : Problem18) : Nat → Problem18 → Prop where
  | root : Called18 initial (initial.measure+1) initial
  | child (k : Nat) (p : Problem18) (bs : List (Branch18 p)) (b : Branch18 p) :
      Called18 initial (k+1) p → rejected p.data=false →
      expansion18 p=some bs → b∈bs → Called18 initial k b.child

theorem called_invariants18 {initial : Problem18} (core : Core18 initial)
    {fuel : Nat} {p : Problem18} (called : Called18 initial fuel p) :
    Core18 p ∧ 0<fuel ∧ (rejected p.data=false → p.measure<fuel) := by
  induction called with
  | root => exact ⟨core,by omega,by intro _; omega⟩
  | child k p bs b previous hr computed member ih =>
    have admissible : Admissible18 p := ⟨ih.1.1,ih.1.2,hr⟩
    have adequate := ih.2.2 hr
    have positive := expansion_callback_fuel_positive18 p bs computed k adequate
    refine ⟨expansion_core18 p admissible bs computed b member,positive,?_⟩
    intro survives
    have smaller := (expansion_surviving18 p admissible bs computed b member survives).2
    omega

theorem called_zero_fallback_unreachable18 {initial : Problem18} (core : Core18 initial)
    (p : Problem18) : ¬Called18 initial 0 p := by
  intro called
  have positive := (called_invariants18 core called).2.1
  omega

theorem called_rejected_immediate18 {initial : Problem18} (core : Core18 initial)
    {fuel : Nat} {p : Problem18} (called : Called18 initial fuel p)
    (hr : rejected p.data=true) :
    solveFuel18 fuel p=none ∧ observedFuel18 fuel p=(none,1) := by
  have positive := (called_invariants18 core called).2.1
  cases fuel with
  | zero => omega
  | succ k => simp only [solveFuel18,observedFuel18,hr,↓reduceIte,and_self]

end SmallDiameterColoring.D3C65.Gain.Solver18
