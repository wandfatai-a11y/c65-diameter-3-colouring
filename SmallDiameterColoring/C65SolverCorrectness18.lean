import SmallDiameterColoring.C65SolverExpansion18
import SmallDiameterColoring.C65SolverInduction18

namespace SmallDiameterColoring.D3C65.Solver18
open Exec D3 Sampling

-- The local certificate is discharged for the actual dispatcher and actual macro-forest.
theorem solveFuel_correct18 (fuel : Nat) (p : Problem18) (hp : Admissible18 p) :
    (∀f,solveFuel18 fuel p=some f → p.Valid f) ∧
    ((∃f,p.Valid f) → ∃f,solveFuel18 fuel p=some f) :=
  solveFuel_correct_of_expansion18 expansion_certified18 fuel p hp

def articleMeasure18 {n : Nat} (G : EGraph n) (s : State n) : Nat := mu (saturate G s)

theorem articleSolve_sound18 {n : Nat} (G : EGraph n) (s : State n)
    (hd : DiameterAtMostThree (simpleOf G)) (f : Coloring n)
    (computed : articleSolve18 G s=some f) : SmallDiameterColoring.Valid G.graph (sem s) f := by
  let t := saturate G s
  have sat : Saturated G t := (saturate_spec G s).1
  by_cases hr : reject t=false
  · have valid := (solveFuel_correct18 (mu t+1) ⟨n,G,t⟩ ⟨hd,sat,hr⟩).1 f computed
    exact ((saturate_spec G s).2.2.2 f).mp valid
  · have ht : reject t=true := by cases h : reject t <;> simp_all
    have impossible : articleSolve18 G s=none := by
      change solveFuel18 (mu t+1) ⟨n,G,t⟩=none
      simp only [solveFuel18,ht,↓reduceIte]
    rw [impossible] at computed
    contradiction

theorem articleSolve_complete18 {n : Nat} (G : EGraph n) (s : State n)
    (hd : DiameterAtMostThree (simpleOf G)) (witness : ∃f,SmallDiameterColoring.Valid G.graph (sem s) f) :
    ∃f,articleSolve18 G s=some f := by
  obtain ⟨f,hf⟩ := witness
  let t := saturate G s
  have valid : SmallDiameterColoring.Valid G.graph (sem t) f := ((saturate_spec G s).2.2.2 f).mpr hf
  have hr : reject t=false := valid_not_reject G t f valid
  exact (solveFuel_correct18 (mu t+1) ⟨n,G,t⟩ ⟨hd,(saturate_spec G s).1,hr⟩).2 ⟨f,valid⟩

theorem articleSolve_decides18 {n : Nat} (G : EGraph n) (s : State n)
    (hd : DiameterAtMostThree (simpleOf G)) :
    (∃f,articleSolve18 G s=some f) ↔ ∃f,SmallDiameterColoring.Valid G.graph (sem s) f := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f,articleSolve_sound18 G s hd f hf⟩
  · exact articleSolve_complete18 G s hd

theorem articleSolve_deterministic18 {n : Nat} (G : EGraph n) (s : State n)
    (f g : Coloring n) (hf : articleSolve18 G s=some f) (hg : articleSolve18 G s=some g) : f=g :=
  Option.some.inj (hf.symm.trans hg)

end SmallDiameterColoring.D3C65.Solver18
