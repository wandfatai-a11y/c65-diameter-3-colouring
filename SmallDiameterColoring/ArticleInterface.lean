import SmallDiameterColoring.CertifiedPrimes
import SmallDiameterColoring.Cost

namespace SmallDiameterColoring
namespace Sampling

def articleInitialMeasure {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : Nat :=
  match (Exec.normalizeC g s).1 with
  | none => 0
  | some t => Exec.mu t

def articleSolve {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : Option (Coloring n) :=
  match (Exec.normalizeC g s).1 with
  | none => none
  | some t => solveD2Executable g t

theorem articleInitialMeasure_spec {n : Nat} (g : Exec.EGraph n) (s t : Exec.State n)
    (h : (Exec.normalizeC g s).1 = some t) :
    articleInitialMeasure g s = Exec.mu t ∧ Exec.Saturated g t ∧
      Exec.reject t = false ∧ ∀ f, Valid g.graph (Exec.sem t) f ↔ Valid g.graph (Exec.sem s) f := by
  have hs := Exec.normalizeC_spec g s
  rw [h] at hs
  exact ⟨by simp [articleInitialMeasure,h],hs.1,hs.2.1,hs.2.2.2⟩

theorem article_initial_rejection_polynomial {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    (Exec.normalizeC g s).2 ≤
      9*n^5+111*n^4+360*n^3+246*n^2+97*n+15 := by
  have hh := Exec.normalizeC_bound g s hs he
  rw [Exec.totalPolynomial_expansion] at hh
  simpa [Nat.pow_succ,Nat.mul_assoc] using hh

theorem articleSolve_spec {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (hd : Exec.DiameterTwo g) :
    (∀ f, articleSolve g s = some f → Valid g.graph (Exec.sem s) f) ∧
    (articleSolve g s = none ↔ ¬ ∃ f, Valid g.graph (Exec.sem s) f) := by
  have hn := Exec.normalizeC_spec g s
  cases he : (Exec.normalizeC g s).1 with
  | none =>
    rw [he] at hn
    constructor
    · intro f hf
      simp [articleSolve,he] at hf
    · simp only [articleSolve,he]
      exact ⟨fun _ => hn,fun _ => True.intro⟩
  | some t =>
    rw [he] at hn
    have ht := solveD2Executable_spec g t hd
    constructor
    · intro f hf
      have ha : solveD2Executable g t = some f := by simpa only [articleSolve,he] using hf
      exact (hn.2.2.2 f).mp (ht.1 f ha)
    · simp only [articleSolve,he]
      rw [ht.2]
      constructor
      · intro hnone ⟨f,hf⟩
        exact hnone ⟨f,(hn.2.2.2 f).mpr hf⟩
      · intro hnone ⟨f,hf⟩
        exact hnone ⟨f,(hn.2.2.2 f).mp hf⟩

end Sampling
end SmallDiameterColoring
