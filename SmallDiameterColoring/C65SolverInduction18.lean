import SmallDiameterColoring.C65SolverContracts18

namespace SmallDiameterColoring.D3C65.Solver18
open Exec D3 Sampling

-- This induction is applied to the concrete expansion certificate in the final module.
-- It does not assume that children depend only on the residual measure.
theorem solveFuel_correct_of_expansion18
    (certify : ∀p : Problem18, Admissible18 p → ∀bs,
      expansion18 p=some bs → GoodExpansion18 p bs) :
    ∀fuel p,Admissible18 p →
      (∀f,solveFuel18 fuel p=some f → p.Valid f) ∧
      ((∃f,p.Valid f) → ∃f,solveFuel18 fuel p=some f) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hp
    exact ⟨fun f h => leafSolve_sound p.graph p.state f h,
      fun h => leafSolve_complete p.graph p.state h⟩
  | succ k ih =>
    intro p hp
    cases he : expansion18 p with
    | none =>
      constructor
      · intro f h
        apply leafSolve_sound p.graph p.state f
        simpa only [solveFuel18,hp.2.2,Bool.false_eq_true,↓reduceIte,he] using h
      · intro h
        obtain ⟨f,hf⟩ := leafSolve_complete p.graph p.state h
        exact ⟨f,by simpa only [solveFuel18,hp.2.2,Bool.false_eq_true,↓reduceIte,he] using hf⟩
    | some bs =>
      have cert := certify p hp bs he
      constructor
      · intro f h
        have selected : bs.findSome? (fun b => (solveFuel18 k b.child).map b.lift)=some f := by
          simpa only [solveFuel18,hp.2.2,Bool.false_eq_true,↓reduceIte,he] using h
        obtain ⟨b,hb,hvalue⟩ := List.exists_of_findSome?_eq_some selected
        cases solved : solveFuel18 k b.child with
        | none => simp [solved] at hvalue
        | some g =>
          have equal : b.lift g=f := by simpa [solved] using hvalue
          rw [←equal]
          exact cert.sound b hb g ((ih b.child (cert.admissible b hb)).1 g solved)
      · rintro ⟨f,hf⟩
        obtain ⟨b,hb,g,hg,_⟩ := cert.complete f hf
        obtain ⟨answer,computed⟩ := (ih b.child (cert.admissible b hb)).2 ⟨g,hg⟩
        cases solved : solveFuel18 (k+1) p with
        | some result => exact ⟨result,rfl⟩
        | none =>
          have hn : bs.findSome? (fun b => (solveFuel18 k b.child).map b.lift)=none := by
            simpa only [solveFuel18,hp.2.2,Bool.false_eq_true,↓reduceIte,he] using solved
          have impossible := (List.findSome?_eq_none_iff.mp hn) b hb
          simp [computed] at impossible

end SmallDiameterColoring.D3C65.Solver18
