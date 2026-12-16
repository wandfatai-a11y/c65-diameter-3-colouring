import SmallDiameterColoring.StateCostExecution

namespace SmallDiameterColoring
namespace Recurrence

noncomputable section

theorem b2_filtered_budget {α : Type} (measure : α → Nat) (keep : α → Bool) (short long : α)
    (C parent ell : ℝ) (hC : 27 ≤ C) (hm : 1 ≤ parent) (hell : 1 ≤ ell)
    (hscale : parent ≤ (2 : ℝ)^ell) (hs : (measure short : ℝ)+1 ≤ parent)
    (hl : (measure long : ℝ) ≤ parent)
    (hdegree : keep long = true → ell^3*parent^2 ≤ 27*(parent-(measure long : ℝ))^3) :
    1+((([short,long] : List α).filter keep).map (fun state => weight C (measure state))).sum ≤
      weight C parent := by
  have hwshort : 0 < weight C (measure short) := Real.rpow_pos_of_pos (by norm_num) _
  have hwlong : 0 < weight C (measure long) := Real.rpow_pos_of_pos (by norm_num) _
  cases hlong : keep long with
  | true =>
    have hb := b2_node_budget C parent ell (measure short) (measure long) hC hm hell hscale
      (by positivity) (by linarith) (by positivity) hl (hdegree hlong)
    cases hshort : keep short <;> simp [List.filter_cons,hshort,hlong] <;> linarith
  | false =>
    have hshortbound := short_weight_factor C parent (parent-(measure short : ℝ))
      (by linarith) (by linarith) (by linarith) (by linarith [show (0 : ℝ) ≤ (measure short : ℝ) by positivity])
    simp only [sub_sub_cancel] at hshortbound
    have hpay := b2_direct_slack C parent (by linarith) hm
    cases hshort : keep short <;> simp [List.filter_cons,hshort,hlong] <;> nlinarith

theorem b2_concrete_survivor_budget {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (initial : Nat) (v : Fin n) (C : ℝ) (hC : 27 ≤ C) (hm : 0 < Exec.mu s)
    (hwithin : Exec.mu s ≤ initial) (hv : Exec.Ternary s v)
    (he : D2.E initial (Exec.mu s) ≤ Exec.destCount g s v) :
    1+((Exec.b2Children g s v).map (fun t => weight C (Exec.mu t))).sum ≤ weight C (Exec.mu s) := by
  let short := Exec.shortChild g s v (Exec.bestColor g s v)
  let long := Exec.child g s v (Exec.bestColor g s v)
  have hs := Exec.b2_short_progress g s v (Exec.bestColor g s v) hv
  have hl := D2.mu_mono s long (Exec.child_restricts g s v (Exec.bestColor g s v))
  apply b2_filtered_budget Exec.mu (fun t => !Exec.reject t) short long C (Exec.mu s) (D2.ell initial)
    hC (by exact_mod_cast hm) (by exact_mod_cast D2.ell_positive initial)
  · have hh := D2.residual_power_bound initial (Exec.mu s) hwithin
    have hc : (Exec.mu s : ℝ) ≤ (2 : ℝ)^(D2.ell initial) := by exact_mod_cast Nat.le_of_lt hh
    simpa only [Real.rpow_natCast] using hc
  · exact_mod_cast hs
  · exact_mod_cast hl
  · intro hkeep
    have hr : Exec.reject long = false := by simpa using hkeep
    have hp := Exec.b2_long_progress g s v (D2.E initial (Exec.mu s)) he hr
    change Exec.mu long+Exec.ceilThird (D2.E initial (Exec.mu s)) ≤ Exec.mu s at hp
    have hdrop : D2.E initial (Exec.mu s) ≤ 3*(Exec.mu s-Exec.mu long) :=
      (Exec.ceilThird_le_iff _ _).mp (by omega)
    have hcube := Nat.pow_le_pow_left hdrop 3
    rw [Nat.mul_pow] at hcube
    have hn := Nat.le_trans (D2.cubeCeil_spec ((D2.ell initial)^3*(Exec.mu s)^2)).1 hcube
    have hc : (D2.ell initial : ℝ)^3*(Exec.mu s : ℝ)^2 ≤
        27*((Exec.mu s-Exec.mu long : Nat) : ℝ)^3 := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega : Exec.mu long ≤ Exec.mu s)] at hc
    exact hc

end
end Recurrence
end SmallDiameterColoring
