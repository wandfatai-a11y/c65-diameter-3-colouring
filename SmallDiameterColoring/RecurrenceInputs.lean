import SmallDiameterColoring.IntegratedSearch

namespace SmallDiameterColoring
namespace Sampling

-- Exact integer inputs for the cube-root potential analysis. No time bound
-- or real concavity theorem is inferred from these inequalities alone.
theorem b1_drop_cube {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (u : Fin n)
    (c : Color) (t : Exec.State n) (he : D2.D (Exec.mu s) ≤ Exec.degreeU g s u)
    (ht : (c,t) ∈ Exec.b1Children g s u) :
    (Exec.mu s)^2 ≤ (Exec.mu s-Exec.mu t)^3 := by
  have hh := (Exec.b1_enumerated_progress g s u _ he c t ht).2
  have hd : D2.D (Exec.mu s) ≤ Exec.mu s-Exec.mu t := by omega
  exact Nat.le_trans (D2.cubeCeil_spec ((Exec.mu s)^2)).1 (Nat.pow_le_pow_left hd 3)

theorem b2_drop_alternatives {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (initial : Nat)
    (v : Fin n) (hv : Exec.Ternary s v) (he : D2.E initial (Exec.mu s) ≤ Exec.destCount g s v)
    (t : Exec.State n) (ht : t ∈ Exec.b2Children g s v) :
    (t = Exec.shortChild g s v (Exec.bestColor g s v) ∧ 1 ≤ Exec.mu s-Exec.mu t) ∨
    (t = Exec.child g s v (Exec.bestColor g s v) ∧
      (D2.ell initial)^3*(Exec.mu s)^2 ≤ 27*(Exec.mu s-Exec.mu t)^3) := by
  have hh := (Exec.b2_children_progress g s v _ hv he t ht).2
  rcases hh with hs | hl
  · exact Or.inl ⟨hs.1,by omega⟩
  · apply Or.inr
    refine ⟨hl.1,?_⟩
    have hd : D2.E initial (Exec.mu s) ≤ 3*(Exec.mu s-Exec.mu t) := by
      have hceil := (Exec.ceilThird_le_iff _ _).mp
        (show Exec.ceilThird (D2.E initial (Exec.mu s)) ≤ Exec.mu s-Exec.mu t by omega)
      exact hceil
    have hp := Nat.pow_le_pow_left hd 3
    rw [Nat.mul_pow] at hp
    exact Nat.le_trans (D2.cubeCeil_spec ((D2.ell initial)^3*(Exec.mu s)^2)).1 hp

theorem final_drop_fraction {n : Nat} (g : Exec.EGraph n) (s t : Exec.State n)
    (family : List (List (Fin n))) (ht : t ∈ candidates g s family) :
    Exec.mu s ≤ 32*(Exec.mu s-Exec.mu t) := by
  have hp := (candidate_progress g s t family ht).2
  omega

theorem cube_tangent_certificate (x y : Nat) (hy : y ≤ x) :
    x^3-y^3 ≤ 3*x^2*(x-y) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hy
  have hpoly : (y+d)^3 = y^3+d*((y+d)*(y+d)+(y+d)*y+y*y) := by
    simp [Nat.pow_succ,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm,Nat.mul_comm,Nat.mul_left_comm]
  have hy' : y ≤ y+d := by omega
  have hxy := Nat.mul_le_mul_left (y+d) hy'
  have hy2 := Nat.mul_le_mul hy' hy'
  have hc : (y+d)*(y+d)+(y+d)*y+y*y ≤ 3*((y+d)*(y+d)) := by omega
  have hh := Nat.mul_le_mul_left d hc
  rw [hpoly,Nat.add_sub_cancel_left]
  simpa [Nat.pow_two,Nat.add_sub_cancel_left,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

end Sampling
end SmallDiameterColoring
