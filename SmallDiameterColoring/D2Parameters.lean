import SmallDiameterColoring.B2

namespace SmallDiameterColoring
namespace D2

def ell (initial : Nat) : Nat := (initial+1).log2+1

theorem ell_bounds (initial : Nat) :
    2^(ell initial-1) < initial+2 ∧ initial+2 ≤ 2^(ell initial) := by
  have hlo := Nat.log2_self_le (show initial+1 ≠ 0 by omega)
  have hhi := Nat.lt_log2_self (n := initial+1)
  simp only [ell, Nat.add_sub_cancel]
  omega

theorem ell_positive (initial : Nat) : 1 ≤ ell initial := by unfold ell; omega

theorem residual_power_bound (initial residual : Nat) (h : residual ≤ initial) :
    residual < 2^(ell initial) := by have := (ell_bounds initial).2; omega

def cubeCeil (target : Nat) : Nat :=
  ((List.range (target+1)).find? fun k => decide (target ≤ k^3)).getD target

theorem cubeCeil_spec (target : Nat) :
    target ≤ (cubeCeil target)^3 ∧ cubeCeil target ≤ target ∧
    ∀ k < cubeCeil target, k^3 < target := by
  unfold cubeCeil
  cases he : (List.range (target+1)).find? (fun k => decide (target ≤ k^3)) with
  | none =>
    have hh := (List.find?_eq_none.mp he) target (by simp)
    have hp := Nat.le_pow (a := target) (b := 3) (by decide)
    simp [hp] at hh
  | some r =>
    change target ≤ r^3 ∧ r ≤ target ∧ ∀ k < r, k^3 < target
    obtain ⟨hp,i,hi,hir,hmin⟩ := List.find?_eq_some_iff_getElem.mp he
    have hir' : i = r := by simpa using hir
    have hb : r ≤ target := by simp only [List.length_range] at hi; omega
    refine ⟨of_decide_eq_true hp,hb,?_⟩
    intro k hk
    have hh := hmin k (by omega)
    simpa using hh

theorem cubeCeil_mono (x y : Nat) (h : x ≤ y) : cubeCeil x ≤ cubeCeil y := by
  by_cases hh : cubeCeil x ≤ cubeCeil y
  · exact hh
  · have hn := (cubeCeil_spec x).2.2 (cubeCeil y) (by omega)
    have hp := (cubeCeil_spec y).1
    omega

theorem cubeCeil_positive (x : Nat) (h : 0 < x) : 0 < cubeCeil x := by
  have hh := (cubeCeil_spec x).1
  by_cases he : cubeCeil x = 0
  · simp [he] at hh; omega
  · omega

def R (residual : Nat) : Nat := cubeCeil residual
def D (residual : Nat) : Nat := cubeCeil (residual^2)
def E (initial residual : Nat) : Nat := cubeCeil ((ell initial)^3*residual^2)
def smallCutoff (initial absolute : Nat) : Nat := max absolute ((ell initial)^20)
def Active (initial residual absolute : Nat) : Prop := smallCutoff initial absolute < residual

theorem threshold_specs (initial residual : Nat) :
    residual ≤ (R residual)^3 ∧ residual^2 ≤ (D residual)^3 ∧
    (ell initial)^3*residual^2 ≤ (E initial residual)^3 :=
  ⟨(cubeCeil_spec _).1,(cubeCeil_spec _).1,(cubeCeil_spec _).1⟩

theorem degree_le_binary_threshold (initial residual : Nat) : D residual ≤ E initial residual := by
  apply cubeCeil_mono
  have hp : 1 ≤ (ell initial)^3 := by
    have h := Nat.pow_le_pow_left (ell_positive initial) 3
    simpa using h
  have hm := Nat.mul_le_mul_right (residual^2) hp
  simpa using hm

theorem active_conditions (initial residual absolute : Nat) (h : Active initial residual absolute) :
    absolute < residual ∧ (ell initial)^20 < residual := by
  unfold Active smallCutoff at h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h,
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h⟩

theorem mu_mono {n : Nat} (s t : Exec.State n) (h : Restricts (Exec.sem t) (Exec.sem s)) :
    Exec.mu t ≤ Exec.mu s := by
  apply List.countP_mono_left
  intro v hv ht
  exact decide_eq_true (show Exec.Ternary s v from fun c => h v c ((of_decide_eq_true ht : Exec.Ternary t v) c))

theorem mu_le_vertices {n : Nat} (s : Exec.State n) : Exec.mu s ≤ n := by
  exact Nat.le_trans List.countP_le_length (by simp)

theorem ell_linear_bound (initial : Nat) : ell initial ≤ initial+2 := by
  have := Nat.log2_le_self (initial+1)
  unfold ell
  omega

theorem E_numeric_bound (n initial residual : Nat) (hi : initial ≤ n) (hr : residual ≤ initial) :
    E initial residual ≤ (n+2)^3*n^2 := by
  have he := (cubeCeil_spec ((ell initial)^3*residual^2)).2.1
  have hl : ell initial ≤ n+2 := Nat.le_trans (ell_linear_bound initial) (by omega)
  exact Nat.le_trans he (Nat.mul_le_mul (Nat.pow_le_pow_left hl 3)
    (Nat.pow_le_pow_left (by omega : residual ≤ n) 2))

end D2
end SmallDiameterColoring
