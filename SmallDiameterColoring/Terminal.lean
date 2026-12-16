import SmallDiameterColoring.TwoSATSolver

namespace SmallDiameterColoring
namespace TwoSAT

theorem small_iff_count {n : Nat} (s : Exec.State n) (v : Fin n) :
    (¬ Exec.Ternary s v) ↔ Exec.colorCount s v ≤ 2 := by
  have hb : Exec.colorCount s v ≤ 3 := by
    exact Nat.le_trans List.countP_le_length (by simp)
  rw [Exec.ternary_iff_count]
  omega

def terminal {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : Option (Coloring n) :=
  match solve n (reduce g (view s)) with
  | none => none
  | some a => some (fun v => decode (view s v) (a v))

theorem terminal_sound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : ∀ v, Exec.colorCount s v ≤ 2) (f : Coloring n)
    (h : terminal g s = some f) : Valid g.graph (Exec.sem s) f := by
  unfold terminal at h
  cases he : solve n (reduce g (view s)) with
  | none => simp [he] at h
  | some a =>
    simp only [he,Option.some.injEq] at h
    subst f
    have hv := reduction_sound g (view s) a ((solve_spec n _).1 a he)
    exact ⟨fun v => (view_spec s v ((small_iff_count s v).mpr (hs v)) _).mp (hv.1 v),hv.2⟩

theorem terminal_complete {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : ∀ v, Exec.colorCount s v ≤ 2) (h : ∃ f, Valid g.graph (Exec.sem s) f) :
    ∃ f, terminal g s = some f ∧ Valid g.graph (Exec.sem s) f := by
  have he := (state_reduction_equisat g s (fun v => (small_iff_count s v).mpr (hs v))).mpr h
  obtain ⟨a,ha,hv⟩ := solve_complete n _ he
  refine ⟨(fun v => decode (view s v) (a v)),?_,?_⟩
  · simp [terminal,ha]
  · apply terminal_sound g s hs
    simp [terminal,ha]

theorem terminal_none_iff {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : ∀ v, Exec.colorCount s v ≤ 2) :
    terminal g s = none ↔ ¬ ∃ f, Valid g.graph (Exec.sem s) f := by
  constructor
  · intro hn he
    obtain ⟨f,hf,_⟩ := terminal_complete g s hs he
    rw [hn] at hf
    contradiction
  · intro hn
    cases he : terminal g s with
    | none => rfl
    | some f => exact False.elim (hn ⟨f,terminal_sound g s hs f he⟩)

end TwoSAT
end SmallDiameterColoring
