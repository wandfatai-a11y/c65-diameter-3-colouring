import SmallDiameterColoring.ConcreteCoverage

namespace SmallDiameterColoring
namespace Sampling

theorem cube_order (x y : Nat) (h : x^3 ≤ y^3) : x ≤ y := by
  by_cases he : x ≤ y
  · exact he
  · have hh := Nat.pow_lt_pow_left (show y < x by omega) (by decide : 3 ≠ 0)
    omega

theorem cubeCeil_upper (t : Nat) (ht : 0 < t) : (D2.cubeCeil t)^3 ≤ 8*t := by
  let c := D2.cubeCeil t
  have hc : 0 < c := D2.cubeCeil_positive t ht
  by_cases hsmall : c ≤ 1
  · have he : c = 1 := by omega
    simp only [show D2.cubeCeil t = 1 from he,Nat.one_pow]
    omega
  · have hp := (D2.cubeCeil_spec t).2.2 (c-1) (by omega)
    have hd : c ≤ 2*(c-1) := by omega
    have hh := Nat.pow_le_pow_left hd 3
    rw [Nat.mul_pow] at hh
    exact Nat.le_trans hh (Nat.mul_le_mul_left 8 (Nat.le_of_lt hp))

theorem RD_lower (measure : Nat) : measure ≤ D2.R measure*D2.D measure := by
  apply cube_order
  rw [Nat.mul_pow]
  have h1 := (D2.cubeCeil_spec measure).1
  have h2 := (D2.cubeCeil_spec (measure^2)).1
  have hh := Nat.mul_le_mul h1 h2
  simpa [D2.R,D2.D,Nat.pow_succ,Nat.mul_comm] using hh

theorem D_square_bound (measure : Nat) (hm : 0 < measure) :
    (D2.D measure)^2 ≤ 4*measure*D2.R measure := by
  have hd := cubeCeil_upper (measure^2) (Nat.pow_pos hm)
  have hh := Nat.pow_le_pow_left hd 2
  have hr := Nat.mul_le_mul_left (measure^3) (D2.cubeCeil_spec measure).1
  have hrr := Nat.mul_le_mul_left 64 hr
  apply cube_order
  have he : ((D2.D measure)^2)^3 = ((D2.D measure)^3)^2 := by
    simp [← Nat.pow_mul]
  rw [he]
  have he1 : (8*measure^2)^2 = 64*(measure^3*measure) := by
    simp [Nat.mul_pow,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [he1] at hh
  have he2 : (4*measure*D2.R measure)^3 = 64*(measure^3*(D2.R measure)^3) := by
    simp [Nat.mul_pow,Nat.mul_assoc]
  rw [he2]
  exact Nat.le_trans hh hrr

theorem ceilDiv_mul_upper (num den : Nat) (hd : 0 < den) :
    ceilDiv num den*den ≤ num+den := by
  have hh := Nat.div_mul_le_self (num+den-1) den
  unfold ceilDiv
  omega

theorem left_after_right_mean (p measure count : Nat) (_hp : 0 < p) (hm : 0 < measure)
    (hright : a*D2.D measure ≤ 24*count) :
    a*a*(p*p) ≤ 24*((leftCutoff p measure)*p*count) := by
  have hk : p*a*D2.R measure ≤ leftCutoff p measure*measure :=
    (ceilDiv_le_iff _ _ _ hm).mp (Nat.le_refl _)
  have h1 := Nat.mul_le_mul_left (a*D2.D measure) hk
  have h2 := Nat.mul_le_mul_right (leftCutoff p measure*measure) hright
  have h3 := Nat.mul_le_mul_left (a*a*p) (RD_lower measure)
  have hh : (a*a*p)*measure ≤ (24*(leftCutoff p measure)*count)*measure := by
    apply Nat.le_trans h3
    exact Nat.le_trans (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h1)
      (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h2)
  have hc := Nat.le_of_mul_le_mul_right hh hm
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right p hc

theorem left_size_numerator (p measure : Nat) (hm : 0 < measure) (hmp : measure ≤ p) :
    measure*(leftCutoff p measure*p) ≤ (a*D2.R measure+1)*(p*p) := by
  have hk := ceilDiv_mul_upper (p*a*D2.R measure) measure hm
  change leftCutoff p measure*measure ≤ _ at hk
  have hh : leftCutoff p measure*measure ≤ p*(a*D2.R measure+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have he : p*a*D2.R measure = p*(a*D2.R measure) := Nat.mul_assoc _ _ _
    omega
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right p hh

theorem right_size_numerator (p measure count : Nat) (hm : 0 < measure) (hmp : measure ≤ p)
    (hc : count ≤ D2.D measure) :
    count*(rightCutoff p measure*p) ≤ (4*a*D2.R measure+1)*(p*p) := by
  have hd : D2.D measure ≤ measure := by
    apply D2.cubeCeil_le_of_cube_bound
    exact Nat.pow_le_pow_right hm (by decide : 2 ≤ 3)
  have hk := ceilDiv_mul_upper (p*a*D2.D measure) measure hm
  change rightCutoff p measure*measure ≤ _ at hk
  have h1 := Nat.mul_le_mul_left (D2.D measure) hk
  have h2 := Nat.mul_le_mul_left (p*a) (D_square_bound measure hm)
  have h3 := Nat.mul_le_mul_left measure (Nat.le_trans hd hmp)
  have hh : (D2.D measure*rightCutoff p measure)*measure ≤
      ((4*a*D2.R measure+1)*p)*measure := by
    have he : D2.D measure*(p*a*D2.D measure+measure) =
        (p*a)*(D2.D measure)^2+measure*D2.D measure := by
      simp [Nat.mul_add,Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [he] at h1
    have ht := Nat.le_trans h1 (Nat.add_le_add h2 h3)
    simpa [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ht
  have hcancel := Nat.le_of_mul_le_mul_right hh hm
  have hcount := Nat.mul_le_mul_right (rightCutoff p measure) hc
  have hfinal := Nat.mul_le_mul_right p (Nat.le_trans hcount hcancel)
  simpa [Nat.mul_assoc] using hfinal

end Sampling
end SmallDiameterColoring

