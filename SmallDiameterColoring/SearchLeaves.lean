import SmallDiameterColoring.FullFamilyCover
import SmallDiameterColoring.Terminal

namespace SmallDiameterColoring
namespace Sampling

theorem pinned_ternaries_small {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (guess : Coloring n) (v : Fin n) :
    ¬ Exec.Ternary (Exec.pinChild g s (ternaryVertices s) guess) v := by
  intro ht
  have hv : Exec.Ternary s v := fun c => Exec.pinChild_restricts g s _ guess v c (ht c)
  have hmem : v ∈ ternaryVertices s := List.mem_filter.mpr
    ⟨List.mem_ofFn.mpr ⟨v,rfl⟩,decide_eq_true hv⟩
  have h0 := (Exec.pin_sem s (ternaryVertices s) guess v 0).mp
    ((Exec.saturate_spec g _).2.1 v 0 (ht 0))
  have h1 := (Exec.pin_sem s (ternaryVertices s) guess v 1).mp
    ((Exec.saturate_spec g _).2.1 v 1 (ht 1))
  have he : (0 : Color) = 1 := (h0.2 hmem).trans (h1.2 hmem).symm
  have := congrArg Fin.val he
  contradiction

def leafSolve {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : Option (Coloring n) :=
  (colorings (ternaryVertices s)).findSome? fun guess =>
    TwoSAT.terminal g (Exec.pinChild g s (ternaryVertices s) guess)

theorem leafSolve_sound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (f : Coloring n)
    (h : leafSolve g s = some f) : Valid g.graph (Exec.sem s) f := by
  obtain ⟨guess,hg,he⟩ := List.exists_of_findSome?_eq_some h
  have hv := TwoSAT.terminal_sound g _
    (fun v => (TwoSAT.small_iff_count _ v).mp (pinned_ternaries_small g s guess v)) f he
  exact ((Exec.pinChild_valid g s (ternaryVertices s) guess f).mp hv).1

theorem leafSolve_complete {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (h : ∃ f, Valid g.graph (Exec.sem s) f) : ∃ f, leafSolve g s = some f := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨guess,hguess,hagree⟩ := colorings_complete (ternaryVertices s) f
  have hv : Valid g.graph (Exec.sem (Exec.pinChild g s (ternaryVertices s) guess)) f :=
    (Exec.pinChild_valid g s _ guess f).mpr ⟨hf,fun v hv => (hagree v hv).symm⟩
  obtain ⟨answer,ha,hvalid⟩ := TwoSAT.terminal_complete g _
    (fun v => (TwoSAT.small_iff_count _ v).mp (pinned_ternaries_small g s guess v)) ⟨f,hv⟩
  cases he : leafSolve g s with
  | some result => exact ⟨result,rfl⟩
  | none =>
    have hn := (List.findSome?_eq_none_iff.mp he) guess hguess
    rw [ha] at hn
    contradiction

end Sampling
end SmallDiameterColoring
