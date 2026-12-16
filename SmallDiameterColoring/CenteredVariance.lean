import SmallDiameterColoring.WeightedSampling

namespace SmallDiameterColoring
namespace Sampling

theorem square_difference_aux (x d : Nat) :
    d*d+2*x*(x+d) = x*x+(x+d)*(x+d) := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.reduceMul,Nat.one_mul]
  simp only [← Nat.mul_assoc]
  omega

theorem deviation_identity (N S x : Nat) :
    (deviation N S x)^2+2*(N*x)*S = (N*x)^2+S^2 := by
  by_cases h : N*x ≤ S
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd]
    have he : deviation N (N*x+d) x = d := by
      simp only [deviation]
      split <;> omega
    rw [he]
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using square_difference_aux (N*x) d
  · have h' : S ≤ N*x := by omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h'
    have he : deviation N S x = d := by simp only [deviation,h,ite_false]; omega
    rw [he,hd]
    have hh := square_difference_aux S d
    simpa [Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm] using hh

theorem sum_constant {α : Type} (xs : List α) (c : Nat) : Exec.sumOn xs (fun _ => c) = xs.length*c := by
  induction xs with
  | nil => simp [Exec.sumOn]
  | cons x xs ih =>
    simp only [Exec.sumOn,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

theorem centered_identity {Ω : Type} (outcomes : List Ω) (X : Ω → Nat) :
    let N := outcomes.length
    let S := Exec.sumOn outcomes X
    Exec.sumOn outcomes (fun ω => (deviation N S (X ω))^2)+N*(S*S) =
      N*N*Exec.sumOn outcomes (fun ω => X ω*X ω) := by
  dsimp only
  let N := outcomes.length
  let S := Exec.sumOn outcomes X
  have hi := sum_congr outcomes _ _ (by intro ω hω; exact deviation_identity N S (X ω))
  rw [Exec.sumOn_add,Exec.sumOn_add] at hi
  have hlinear : Exec.sumOn outcomes (fun ω => 2*(N*X ω)*S) = (2*N*S)*S := by
    have he : (fun ω => 2*(N*X ω)*S) = fun ω => (2*N*S)*X ω := by
      funext ω; simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [he,sum_scale]
  have hsquare : Exec.sumOn outcomes (fun ω => (N*X ω)^2) = (N*N)*Exec.sumOn outcomes (fun ω => X ω*X ω) := by
    have he : (fun ω => (N*X ω)^2) = fun ω => (N*N)*(X ω*X ω) := by
      funext ω; simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [he,sum_scale]
  rw [hlinear,hsquare,sum_constant] at hi
  have he1 : 2*N*S*S = 2*(N*(S*S)) := by simp [Nat.mul_assoc]
  have he2 : N*S^2 = N*(S*S) := by simp [Nat.pow_succ]
  change Exec.sumOn outcomes (fun ω => (deviation N S (X ω))^2)+N*(S*S) = N*N*Exec.sumOn outcomes (fun ω => X ω*X ω)
  change Exec.sumOn outcomes (fun ω => (deviation N S (X ω))^2)+2*N*S*S =
    (N*N)*Exec.sumOn outcomes (fun ω => X ω*X ω)+N*S^2 at hi
  rw [he1,he2] at hi
  omega

theorem centered_bound {Ω : Type} (outcomes : List Ω) (X : Ω → Nat) (D : Nat)
    (h : outcomes.length*Exec.sumOn outcomes (fun ω => X ω*X ω) ≤
      (Exec.sumOn outcomes X)*(Exec.sumOn outcomes X)+D*outcomes.length*Exec.sumOn outcomes X) :
    Exec.sumOn outcomes (fun ω => (deviation outcomes.length (Exec.sumOn outcomes X) (X ω))^2) ≤
      D*outcomes.length*outcomes.length*Exec.sumOn outcomes X := by
  have hi := centered_identity outcomes X
  dsimp only at hi
  have hm := Nat.mul_le_mul_left outcomes.length h
  have he : outcomes.length*(D*outcomes.length*Exec.sumOn outcomes X) =
      D*outcomes.length*outcomes.length*Exec.sumOn outcomes X := by
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  simp only [Nat.mul_add] at hm
  rw [he] at hm
  have he' : outcomes.length*(outcomes.length*Exec.sumOn outcomes (fun ω => X ω*X ω)) =
      outcomes.length*outcomes.length*Exec.sumOn outcomes (fun ω => X ω*X ω) := by simp [Nat.mul_assoc]
  rw [he'] at hm
  omega

theorem weighted_lower_tail {Ω I : Type} [DecidableEq I]
    (outcomes : List Ω) (anchors : List I) (weight : I → Nat) (selected : Ω → I → Bool)
    (m D : Nat) (hnd : anchors.Nodup) (hw : ∀ i ∈ anchors, weight i ≤ D)
    (hs : ∀ i ∈ anchors, outcomes.countP (fun ω => selected ω i) = m)
    (hp : ∀ i ∈ anchors, ∀ j ∈ anchors, i ≠ j →
      outcomes.length*outcomes.countP (fun ω => selected ω i && selected ω j) = m*m)
    (hmean : 0 < Exec.sumOn outcomes (covered anchors weight selected)) :
    (Exec.sumOn outcomes (covered anchors weight selected))*outcomes.countP
      (fun ω => decide (2*(outcomes.length*covered anchors weight selected ω) <
        Exec.sumOn outcomes (covered anchors weight selected))) ≤ 4*D*outcomes.length*outcomes.length := by
  have hm := weighted_second_moment_bound outcomes anchors weight selected m D hnd hw hs hp
  have hc := centered_bound outcomes (covered anchors weight selected) D hm
  have ht := chebyshev_lower outcomes (covered anchors weight selected) outcomes.length
    (Exec.sumOn outcomes (covered anchors weight selected))
  have hh := Nat.le_trans ht (Nat.mul_le_mul_left 4 hc)
  apply Nat.le_of_mul_le_mul_left (c := Exec.sumOn outcomes (covered anchors weight selected)) _ hmean
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

end Sampling
end SmallDiameterColoring
