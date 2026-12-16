import SmallDiameterColoring.C65GainPreservation18

namespace SmallDiameterColoring.D3C65.Gain.Solver18
open Exec D3 Sampling Parameters18 Phase18

-- Rejected attempted children remain in the source list. The induction therefore
-- requires the preserved structural core, and handles rejection explicitly.
theorem solveFuel_correct18 : ∀fuel p,Core18 p →
    (∀f,solveFuel18 fuel p=some f → p.Models f) ∧
    ((∃f,p.Models f) → ∃f,solveFuel18 fuel p=some f) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hp
    exact ⟨fun f h => leaf_sound18 p.data f h,fun h => leaf_complete18 p.data h⟩
  | succ k ih =>
    intro p hp
    by_cases rejectedHere : rejected p.data=true
    · constructor
      · intro f h
        simp only [solveFuel18,rejectedHere,↓reduceIte] at h
        contradiction
      · intro h
        exact False.elim (rejected_sound p.data rejectedHere h)
    · have notRejected : rejected p.data=false := Bool.eq_false_iff.mpr rejectedHere
      have admissible : Admissible18 p := ⟨hp.1,hp.2,notRejected⟩
      cases he : expansion18 p with
      | none =>
        constructor
        · intro f h
          apply leaf_sound18 p.data f
          simpa only [solveFuel18,notRejected,Bool.false_eq_true,↓reduceIte,he] using h
        · intro h
          obtain ⟨f,hf⟩ := leaf_complete18 p.data h
          exact ⟨f,by simpa only [solveFuel18,notRejected,Bool.false_eq_true,↓reduceIte,he] using hf⟩
      | some bs =>
        have core := expansion_core18 p admissible bs he
        constructor
        · intro f h
          have selected : bs.findSome? (fun b => (solveFuel18 k b.child).map b.lift)=some f := by
            simpa only [solveFuel18,notRejected,Bool.false_eq_true,↓reduceIte,he] using h
          obtain ⟨b,hb,hvalue⟩ := List.exists_of_findSome?_eq_some selected
          cases solved : solveFuel18 k b.child with
          | none => simp [solved] at hvalue
          | some g =>
            have equal : b.lift g=f := by simpa [solved] using hvalue
            exact (expansion_coverage18 p admissible bs he f).mpr
              ⟨b,hb,g,(ih b.child (core b hb)).1 g solved,equal⟩
        · rintro ⟨f,hf⟩
          obtain ⟨b,hb,g,hg,_⟩ := (expansion_coverage18 p admissible bs he f).mp hf
          obtain ⟨answer,computed⟩ := (ih b.child (core b hb)).2 ⟨g,hg⟩
          cases solved : solveFuel18 (k+1) p with
          | some result => exact ⟨result,rfl⟩
          | none =>
            have hn : bs.findSome? (fun b => (solveFuel18 k b.child).map b.lift)=none := by
              simpa only [solveFuel18,notRejected,Bool.false_eq_true,↓reduceIte,he] using solved
            have impossible := (List.findSome?_eq_none_iff.mp hn) b hb
            simp [computed] at impossible

def articleMeasure18 {n : Nat} (I : Instance n) : Nat := (ternarySet (close I)).card

theorem closed_initial_core18 {n : Nat} (I : Instance n)
    (hd : DiameterAtMostThree (strongShadow I)) : Core18 ⟨n,close I⟩ := by
  have eq := congrArg simpleOf (close_shadow_frozen I)
  simp only [shadowGraph_simple] at eq
  exact ⟨eq ▸ hd,(close_spec I).1⟩

theorem articleSolve_sound18 {n : Nat} (I : Instance n)
    (hd : DiameterAtMostThree (strongShadow I)) (f : Coloring n)
    (computed : articleSolve18 I=some f) : Models I f := by
  have valid := (solveFuel_correct18 ((ternarySet (close I)).card+1) ⟨n,close I⟩
    (closed_initial_core18 I hd)).1 f computed
  exact ((close_spec I).2.1 f).mp valid

theorem articleSolve_complete18 {n : Nat} (I : Instance n)
    (hd : DiameterAtMostThree (strongShadow I)) (witness : ∃f,Models I f) :
    ∃f,articleSolve18 I=some f := by
  obtain ⟨f,hf⟩ := witness
  have valid : Models (close I) f := ((close_spec I).2.1 f).mpr hf
  exact (solveFuel_correct18 ((ternarySet (close I)).card+1) ⟨n,close I⟩
    (closed_initial_core18 I hd)).2 ⟨f,valid⟩

theorem articleSolve_decides18 {n : Nat} (I : Instance n)
    (hd : DiameterAtMostThree (strongShadow I)) :
    (∃f,articleSolve18 I=some f) ↔ ∃f,Models I f := by
  constructor
  · rintro ⟨f,hf⟩; exact ⟨f,articleSolve_sound18 I hd f hf⟩
  · exact articleSolve_complete18 I hd

theorem articleSolve_deterministic18 {n : Nat} (I : Instance n) (f g : Coloring n)
    (hf : articleSolve18 I=some f) (hg : articleSolve18 I=some g) : f=g :=
  Option.some.inj (hf.symm.trans hg)

end SmallDiameterColoring.D3C65.Gain.Solver18
