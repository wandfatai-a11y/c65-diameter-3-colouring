import SmallDiameterColoring.C65SampleController18
import SmallDiameterColoring.C65TreeCounting18

namespace SmallDiameterColoring.D3C65.Controller18
open Exec
open SmallDiameterColoring.C65.Geometry17

theorem Certified18.progress_tree {n : Nat} {G : EGraph n} {initial : State n}
    {seeds : List (Fin n)} {guess : Coloring n} {paths : Finset (Route n)} {q : Nat}
    {t : PhaseTree18 n} (cert : Certified18 G initial seeds guess paths q t) :
    ProgressTree18 q t := by
  induction cert with
  | rejected s inv hr => exact .rejected s
  | exit s inv hr he => exact .exit s
  | step s v c l r inv hr he sel full le re short long lc rc ihl ihr =>
    refine .step s v c l r ihl ihr ?_ ?_ ?_
    · simpa only [le] using short
    · simpa only [re] using child_mu_drop18 G s v c full
    · simpa only [re] using long

theorem Certified18.reject_leaves {n : Nat} {G : EGraph n} {initial : State n}
    {seeds : List (Fin n)} {guess : Coloring n} {paths : Finset (Route n)} {q : Nat}
    {t : PhaseTree18 n} (cert : Certified18 G initial seeds guess paths q t) : RejectLeaves18 t := by
  induction cert with
  | rejected s inv hr => trivial
  | exit s inv hr he => trivial
  | step s v c l r inv hr he sel full le re short long lc rc ihl ihr => exact ⟨hr,ihl,ihr⟩

end SmallDiameterColoring.D3C65.Controller18
