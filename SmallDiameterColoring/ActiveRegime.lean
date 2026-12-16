import SmallDiameterColoring.D2Parameters

namespace SmallDiameterColoring
namespace D2

def absoluteM0 : Nat := 96^3*8

theorem cubeCeil_le_of_cube_bound (target k : Nat) (h : target ≤ k^3) : cubeCeil target ≤ k := by
  by_cases hk : cubeCeil target ≤ k
  · exact hk
  · have hh := (cubeCeil_spec target).2.2 k (by omega)
    omega

theorem ell_scale_bound (l residual : Nat)
    (hsmall : absoluteM0 < residual) (hactive : l^20 < residual) :
    96^3*l^3 ≤ residual := by
  by_cases hl : l ≤ 2
  · have hp := Nat.pow_le_pow_left hl 3
    have hm := Nat.mul_le_mul_left (96^3) hp
    unfold absoluteM0 at hsmall
    exact Nat.le_trans (by simpa using hm) (Nat.le_of_lt hsmall)
  · have h3 : 3 ≤ l := by omega
    have hp := Nat.pow_le_pow_left h3 17
    have hc : 96^3 ≤ 3^17 := by decide
    have hh := Nat.mul_le_mul_right (l^3) (Nat.le_trans hc hp)
    have he : l^17*l^3 = l^20 := by rw [← Nat.pow_add]
    rw [he] at hh
    exact Nat.le_trans hh (Nat.le_of_lt hactive)

theorem scaled_cube_bound (l residual : Nat) (hscale : 96^3*l^3 ≤ residual)
    (hres : 96 ≤ residual) : l^3*residual^2 ≤ (residual/48)^3 := by
  let k := residual/48
  have hk : residual ≤ 96*k := by dsimp [k]; omega
  have ha := Nat.mul_le_mul_right (residual^2) hscale
  have hb := Nat.pow_le_pow_left hk 3
  rw [Nat.mul_pow] at hb
  have hnormalize : (96^3*l^3)*residual^2 = 96^3*(l^3*residual^2) := by
    simp only [Nat.mul_assoc]
  rw [hnormalize] at ha
  have he : residual*residual^2 = residual^3 := by simp [Nat.pow_succ,Nat.mul_comm]
  rw [he] at ha
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans ha hb) (by decide : 0 < 96^3)

theorem active_E_bound (initial residual : Nat) (h : Active initial residual absoluteM0) :
    E initial residual + 1 ≤ residual/24 := by
  have hc := active_conditions initial residual absoluteM0 h
  have hm : 96 ≤ residual := by
    have hconst : 96 ≤ absoluteM0 := by decide
    omega
  have hscale := ell_scale_bound (ell initial) residual hc.1 hc.2
  have hcube := scaled_cube_bound (ell initial) residual hscale hm
  have he := cubeCeil_le_of_cube_bound _ (residual/48) hcube
  change E initial residual ≤ residual/48 at he
  have hh : residual/48+1 ≤ residual/24 := by omega
  omega

theorem exists_absolute_M0 : ∃ M0 : Nat, ∀ initial residual,
    Active initial residual M0 → 24*(E initial residual+1) ≤ residual := by
  refine ⟨absoluteM0,?_⟩
  intro initial residual h
  have he := active_E_bound initial residual h
  have hh := Nat.div_mul_le_self residual 24
  have hm := Nat.mul_le_mul_right 24 he
  omega

end D2
end SmallDiameterColoring
