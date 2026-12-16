import SmallDiameterColoring.C65ConcreteBudget18

namespace SmallDiameterColoring.D3C65.Analysis18
open SmallDiameterColoring.D3C65.Analysis
noncomputable section

-- States of the same measure may have different work and different children.
theorem state_level_accounting18 {S : Type} (measure : S → Nat) (T W : S → ℝ)
    (children : S → List S) (P : ℝ) (hP : 0≤P) (hW : ∀s,0≤W s)
    (descent : ∀s,∀c∈children s,measure c<measure s)
    (recurrence : ∀s,T s≤P*W s+((children s).map T).sum)
    (conservation : ∀s,((children s).map W).sum≤W s) :
    ∀s,T s≤P*((measure s:ℝ)+1)*W s := by
  have all : ∀m,∀s,measure s=m → T s≤P*((m:ℝ)+1)*W s := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s equality
      have point : ∀c∈children s,T c≤P*(m:ℝ)*W c := by
        intro c hc
        have smaller : measure c<m := by simpa only [equality] using descent s c hc
        have bound := ih (measure c) smaller c rfl
        have mBound : (measure c:ℝ)+1≤m := by exact_mod_cast smaller
        have paid := mul_le_mul_of_nonneg_left mBound hP
        exact bound.trans (mul_le_mul_of_nonneg_right paid (hW c))
      have summed := List.sum_le_sum (l:=children s) point
      have scaled : ((children s).map fun c => P*(m:ℝ)*W c).sum=
          P*(m:ℝ)*((children s).map W).sum := by
        induction children s with
        | nil => simp
        | cons c cs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
      rw [scaled] at summed
      have paid := mul_le_mul_of_nonneg_left (conservation s)
        (mul_nonneg hP (Nat.cast_nonneg m))
      have localBound := recurrence s
      nlinarith
  intro s
  exact all (measure s) s rfl

theorem psi_state_accounting18 {S : Type} (measure : S → Nat) (T : S → ℝ)
    (children : S → List S) (P A : ℝ) (hP : 0≤P)
    (descent : ∀s,∀c∈children s,measure c<measure s)
    (recurrence : ∀s,T s≤P*weight A (measure s)+((children s).map T).sum)
    (conservation : ∀s,((children s).map fun c => weight A (measure c)).sum≤weight A (measure s)) :
    ∀s,T s≤P*((measure s:ℝ)+1)*weight A (measure s) :=
  state_level_accounting18 measure T (fun s => weight A (measure s)) children P hP
    (fun s => (weight_pos A (measure s)).le) descent recurrence conservation

end
end SmallDiameterColoring.D3C65.Analysis18
