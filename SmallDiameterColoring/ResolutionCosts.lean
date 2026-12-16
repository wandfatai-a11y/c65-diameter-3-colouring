import SmallDiameterColoring.TwoSATSolver

namespace SmallDiameterColoring
namespace TwoSAT

def widthBound (n : Nat) : Nat := (2+2*n)*(2+2*n)

theorem widthBound_mono (n k : Nat) (h : k ≤ n) : widthBound k ≤ widthBound n := by
  exact Nat.mul_le_mul (by omega) (by omega)

theorem parts_length {n : Nat} (f : Formula (n+1)) :
    (bases f).length ≤ f.length ∧ (positives f).length ≤ f.length ∧
    (negatives f).length ≤ f.length :=
  ⟨List.length_filterMap_le _ _,List.length_filterMap_le _ _,List.length_filterMap_le _ _⟩

theorem eliminate_length {n : Nat} (f : Formula (n+1)) :
    (eliminate f).length ≤ f.length+f.length*f.length := by
  have hb := parts_length f
  have hm := Nat.mul_le_mul hb.2.1 hb.2.2
  have he : (eliminate f).length = (bases f).length+(positives f).length*(negatives f).length := by
    unfold eliminate
    rw [List.length_append,Exec.length_flatMap_const _ _ (negatives f).length (by intro p hp; simp)]
  omega

-- Exact schedule of formula widths along the single recursive path of solve.
def widths : (n : Nat) → Formula n → List Nat
  | 0,f => [f.length]
  | n+1,f => f.length :: widths n (canonical (eliminate f))

theorem widths_length (n : Nat) (f : Formula n) : (widths n f).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [widths,ih]

theorem widths_bounded (n : Nat) (f : Formula n) (hf : f.length ≤ widthBound n) :
    ∀ m ∈ widths n f, m ≤ widthBound n := by
  induction n with
  | zero => simpa [widths] using hf
  | succ n ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hf
    · exact Nat.le_trans (ih _ (canonical_length _) m hm) (widthBound_mono _ _ (by omega))

-- This is an explicit charging PLAN, not an operational cost semantics for solve.
-- Its algebraic bound must not be confused with a proof of CPU/word-operation cost.
def stageBudget (n m : Nat) : Nat :=
  100*(n+1)*(m+1)*(m+1)*(widthBound n+1)

theorem stageBudget_mono (n k m t : Nat) (hn : k ≤ n) (hm : t ≤ m) :
    stageBudget k t ≤ stageBudget n m := by
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul
    · apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_left 100 (by omega)
      · omega
    · omega
  · have := widthBound_mono n k hn; omega

def scheduleBudget : (n : Nat) → Formula n → Nat
  | 0,f => stageBudget 0 f.length
  | n+1,f => stageBudget (n+1) f.length + scheduleBudget n (canonical (eliminate f))

theorem scheduleBudget_bound (n : Nat) (f : Formula n) (hf : f.length ≤ widthBound n) :
    scheduleBudget n f ≤ (n+1)*stageBudget n (widthBound n) := by
  induction n with
  | zero => simpa [scheduleBudget] using stageBudget_mono 0 0 (widthBound 0) f.length (by omega) hf
  | succ n ih =>
    have hi := ih (canonical (eliminate f)) (canonical_length (eliminate f))
    have hs := stageBudget_mono (n+1) n (widthBound (n+1)) (widthBound n) (by omega)
      (widthBound_mono _ _ (by omega))
    have ht := Nat.le_trans hi (Nat.mul_le_mul_left (n+1) hs)
    have hh := stageBudget_mono (n+1) (n+1) (widthBound (n+1)) f.length (by omega) hf
    change stageBudget (n+1) f.length + scheduleBudget n (canonical (eliminate f)) ≤ _
    have he : (n+1+1)*stageBudget (n+1) (widthBound (n+1)) =
        stageBudget (n+1) (widthBound (n+1))+(n+1)*stageBudget (n+1) (widthBound (n+1)) := by
      rw [Nat.add_mul]; omega
    rw [he]
    exact Nat.add_le_add hh ht

end TwoSAT
end SmallDiameterColoring
