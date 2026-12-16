import SmallDiameterColoring.ActiveRegime
import SmallDiameterColoring.AffineCounts

namespace SmallDiameterColoring
namespace Sampling

def a : Nat := 4096
def K : Nat := 4*(6*a+2)
def cutoffM0 : Nat := 16384^3
def ceilDiv (num den : Nat) : Nat := (num+den-1)/den

theorem ceilDiv_le_iff (num den bound : Nat) (hd : 0 < den) :
    ceilDiv num den ≤ bound ↔ num ≤ bound*den := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul hd]
  omega

theorem cutoff_weights_valid (measure : Nat) (hlarge : cutoffM0 ≤ measure) :
    a*D2.R measure ≤ measure ∧ a*D2.D measure ≤ measure := by
  have hm : 8192 ≤ measure := by
    have hc : 8192 ≤ cutoffM0 := by decide
    omega
  have hk : measure ≤ 16384*(measure/8192) := by omega
  have ha := Nat.mul_le_mul_right (measure^2) hlarge
  have hb := Nat.pow_le_pow_left hk 3
  rw [Nat.mul_pow] at hb
  have hnormalize : cutoffM0*measure^2 ≤ measure^3 := by
    exact Nat.le_trans ha (by simp [Nat.pow_succ,Nat.mul_comm])
  have hc : measure^2 ≤ (measure/8192)^3 := by
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hnormalize hb) (by decide : 0 < 16384^3)
  have hD := D2.cubeCeil_le_of_cube_bound (measure^2) (measure/8192) hc
  change D2.D measure ≤ measure/8192 at hD
  have hR : D2.R measure ≤ D2.D measure :=
    D2.cubeCeil_mono measure (measure^2) (Nat.le_pow (by decide))
  unfold a
  constructor <;> omega

def leftCutoff (p measure : Nat) : Nat := ceilDiv (p*a*D2.R measure) measure
def rightCutoff (p measure : Nat) : Nat := ceilDiv (p*a*D2.D measure) measure

theorem cutoffs_valid (p measure : Nat) (hlarge : cutoffM0 ≤ measure) :
    leftCutoff p measure ≤ p ∧ rightCutoff p measure ≤ p := by
  have hm : 0 < measure := by
    have hc : 0 < cutoffM0 := by decide
    omega
  have hw := cutoff_weights_valid measure hlarge
  constructor
  · apply (ceilDiv_le_iff _ _ _ hm).mpr
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left p hw.1
  · apply (ceilDiv_le_iff _ _ _ hm).mpr
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left p hw.2

-- Numerator form of 48/a+24/a^2 < 1/32, not a floating-point test.
theorem original_failure_constants : 32*(48*a+24) < a*a := by decide

def ternaryVertices {n : Nat} (s : Exec.State n) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (Exec.Ternary s v)

theorem ternaryVertices_length {n : Nat} (s : Exec.State n) :
    (ternaryVertices s).length = Exec.mu s := List.countP_eq_length_filter.symm

theorem idxOf_injective_mem {α : Type} [DecidableEq α] (xs : List α) (u v : α)
    (hu : u ∈ xs) (hv : v ∈ xs) (he : xs.idxOf u = xs.idxOf v) : u = v := by
  induction xs with
  | nil => simp at hu
  | cons x xs ih =>
    by_cases hux : u = x
    · subst u
      by_cases hvx : v = x
      · exact hvx.symm
      · simp [List.idxOf_cons,cond_eq_if,beq_iff_eq,hvx,Ne.symm hvx] at he
    · by_cases hvx : v = x
      · subst v
        simp [List.idxOf_cons,cond_eq_if,beq_iff_eq,hux,Ne.symm hux] at he
      · have hu' := (List.mem_cons.mp hu).resolve_left hux
        have hv' := (List.mem_cons.mp hv).resolve_left hvx
        apply ih hu' hv'
        simpa [List.idxOf_cons,cond_eq_if,beq_iff_eq,hux,hvx,Ne.symm hux,Ne.symm hvx] using he

def labelVertex {n : Nat} (s : Exec.State n) (p : Nat) (hp : Exec.mu s ≤ p)
    (v : {v : Fin n // Exec.Ternary s v}) : Fin p :=
  ⟨(ternaryVertices s).idxOf v.1, by
    have hv : v.1 ∈ ternaryVertices s :=
      List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨v.1,rfl⟩,decide_eq_true v.2⟩
    have hh := List.idxOf_lt_length hv
    rw [ternaryVertices_length] at hh
    omega⟩

theorem labelVertex_injective {n : Nat} (s : Exec.State n) (p : Nat) (hp : Exec.mu s ≤ p)
    (u v : {v : Fin n // Exec.Ternary s v}) (he : labelVertex s p hp u = labelVertex s p hp v) : u = v := by
  apply Subtype.eq
  apply idxOf_injective_mem (ternaryVertices s)
  · exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨u.1,rfl⟩,decide_eq_true u.2⟩
  · exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨v.1,rfl⟩,decide_eq_true v.2⟩
  · exact congrArg Fin.val he

end Sampling
end SmallDiameterColoring
