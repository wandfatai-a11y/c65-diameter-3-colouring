import SmallDiameterColoring.C65GlobalBound18

namespace SmallDiameterColoring.D3C65.Solver18
open Exec
open SmallDiameterColoring.D3C65.Analysis18
open SmallDiameterColoring.D3C65.Analysis

abbrev Observed18 (p : Problem18) := Option (Coloring p.vertices) × Nat

def scanObserved18 (run : (p : Problem18) → Observed18 p) (p : Problem18) :
    List (Branch18 p) → Observed18 p
  | [] => (none,0)
  | b::bs =>
    let current := run b.child
    match current.1 with
    | some f => (some (b.lift f),current.2)
    | none =>
      let tail := scanObserved18 run p bs
      (tail.1,current.2+tail.2)

def observedFuel18 : (fuel : Nat) → (p : Problem18) → Observed18 p
  | 0,p => (Sampling.leafSolve p.graph p.state,1+3^p.measure)
  | k+1,p => if Exec.reject p.state then (none,1) else
      match expansion18 p with
      | none => (Sampling.leafSolve p.graph p.state,1+3^p.measure)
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
    (scanObserved18 run p bs).2≤(bs.map fun b => (run b.child).2).sum := by
  induction bs with
  | nil => simp [scanObserved18]
  | cons b bs ih =>
    cases h : (run b.child).1 with
    | none => simpa only [scanObserved18,h,List.map_cons,List.sum_cons] using Nat.add_le_add_left ih (run b.child).2
    | some f => simp [scanObserved18,h]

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
        have points := List.sum_le_sum (l:=bs) (fun b _ => ih b.child)
        exact Nat.add_le_add_left (bound.trans points) (directEvents18 p)

def articleObserved18 {n : Nat} (G : EGraph n) (s : State n) : Option (Coloring n) × Nat :=
  let t := saturate G s
  let result := observedFuel18 (mu t+1) ⟨n,G,t⟩
  (result.1,1+result.2)

theorem article_observed_value18 {n : Nat} (G : EGraph n) (s : State n) :
    (articleObserved18 G s).1=articleSolve18 G s :=
  observed_source_value18 (mu (saturate G s)+1) ⟨n,G,saturate G s⟩

theorem article_observed_event_bound18 :
    ∃K : ℝ,0<K ∧ ∀{nv : Nat} (G : EGraph nv) (s : State nv),
      D3.DiameterAtMostThree (D3.simpleOf G) →
      ((articleObserved18 G s).2:ℝ)≤K*((nv:ℝ)+1)*weight globalExponent18 (articleMeasure18 G s) := by
  obtain ⟨K,kp,bound⟩ := article_vertex_event_bound18
  refine ⟨K,kp,?_⟩
  intro nv G s hd
  have actual : (articleObserved18 G s).2≤articleEvents18 G s :=
    Nat.add_le_add_left (observed_complete_envelope18 _ _) 1
  have cast : ((articleObserved18 G s).2:ℝ)≤(articleEvents18 G s:ℝ) := by exact_mod_cast actual
  exact cast.trans (bound G s hd)

end SmallDiameterColoring.D3C65.Solver18
