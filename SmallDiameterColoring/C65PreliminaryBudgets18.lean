import SmallDiameterColoring.C65PreliminaryContracts18
import SmallDiameterColoring.C65BranchBudgets17
import SmallDiameterColoring.C65ConcreteBudget18

namespace SmallDiameterColoring.D3C65.Preliminary18
open Exec D3 Parameters18 Analysis18
open SmallDiameterColoring.D3C65.Analysis
open SmallDiameterColoring.C65.BranchBudgets17
noncomputable section

def stateWeight18 {n : Nat} (s : State n) : ℝ := weight globalExponent18 (mu s)

theorem weight_monotone18 {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    weight globalExponent18 a≤weight globalExponent18 b := by
  unfold weight
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
  exact mul_le_mul_of_nonneg_left (psi_mono ha hab) (by norm_num [globalExponent18])

theorem list_weight_bound18 {S : Type} (xs : List S) (w : S → ℝ) (B : ℝ)
    (point : ∀s∈xs,w s≤B) : (xs.map w).sum≤(xs.length:ℝ)*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := point x (by simp)
    have rest := ih (by intro s hs; exact point s (by simp [hs]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem short_only_budget18 {m k : Nat} (hm : 0<m) (hk : k+1≤m) :
    1+weight globalExponent18 k≤weight globalExponent18 m := by
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have mone : (1:ℝ)≤m := by exact_mod_cast hm
  have realDrop : (k:ℝ)+1≤m := by exact_mod_cast hk
  have drop : (1:ℝ)≤(m:ℝ)-k := by linarith
  have upper : (m:ℝ)-k≤m := by have nn : (0:ℝ)≤k := Nat.cast_nonneg k; linarith
  have first := short_factor (A:=globalExponent18) (by norm_num [globalExponent18]) mp drop upper
  have small : (m:ℝ)-((m:ℝ)-k)=k := by ring
  rw [small] at first
  have lower := shortSlack_lower (A:=globalExponent18) (by norm_num [globalExponent18]) mone
  have positive : 0≤shortSlack globalExponent18 m :=
    (by positivity : (0:ℝ)≤1/(2*m)).trans lower
  have scaled := (div_le_iff₀ (by positivity : (0:ℝ)<2*m)).mp lower
  have parent := psi_weight_pays_linear (A:=globalExponent18) (by norm_num [globalExponent18]) mone
  have paid := mul_le_mul_of_nonneg_left parent positive
  nlinarith

theorem delta_child_factor18 {n : Nat} (s t : State n) (hm : 0<mu s)
    (drop : mu t+delta18 (mu s)≤mu s) :
    stateWeight18 t≤(1/8)*stateWeight18 s := by
  have realDrop : (mu t:ℝ)+(delta18 (mu s):ℝ)≤mu s := by exact_mod_cast drop
  have loss : (delta18 (mu s):ℝ)≤(mu s:ℝ)-(mu t:ℝ) := by linarith
  have upper : (mu s:ℝ)-(mu t:ℝ)≤mu s := by have nn : (0:ℝ)≤mu t := Nat.cast_nonneg _; linarith
  have bound := delta_threshold_factor (C:=32) (m:=mu s) (A:=globalExponent18)
    (t:=(mu s:ℝ)-(mu t:ℝ)) (by decide) hm (by norm_num [globalExponent18]) loss upper
  have same : (mu s:ℝ)-((mu s:ℝ)-(mu t:ℝ))=mu t := by ring
  simpa only [same,stateWeight18] using bound

theorem all_delta_children_budget18 {n : Nat} (s : State n) (children : List (State n))
    (hm : 0<mu s) (count : children.length≤6)
    (drop : ∀t∈children,mu t+delta18 (mu s)≤mu s) :
    1+(children.map stateWeight18).sum≤stateWeight18 s := by
  have sum := list_weight_bound18 children stateWeight18 ((1/8)*stateWeight18 s)
    (fun t ht => delta_child_factor18 s t hm (drop t ht))
  have card : (children.length:ℝ)≤6 := by exact_mod_cast count
  have scaled := mul_le_mul_of_nonneg_right card
    (mul_nonneg (by norm_num : (0:ℝ)≤1/8) (weight_pos globalExponent18 (mu s)).le)
  have parent := psi_weight_pays_linear (A:=globalExponent18) (m:=(mu s:ℝ))
    (by norm_num [globalExponent18]) (by exact_mod_cast hm)
  have one : (1:ℝ)≤mu s := by exact_mod_cast hm
  unfold stateWeight18 at sum scaled ⊢
  nlinarith

theorem b1_children_budget18 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (hm : 0<mu s) (eligible : Eligible18 G s (.b1 v)) :
    1+((straightChildren18 G s (.b1 v)).map stateWeight18).sum≤stateWeight18 s := by
  apply all_delta_children_budget18 s _ hm (straight_children_length18 G s _)
  intro t ht
  exact (preliminary_straight_progress18 G s _ eligible t ht).2

theorem b4_adjacent_children_budget18 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n)
    (hm : 0<mu s) (adjacent : G.graph.Adj v z) (eligible : Eligible18 G s (.b4 v z)) :
    1+((straightChildren18 G s (.b4 v z)).map stateWeight18).sum≤stateWeight18 s := by
  apply all_delta_children_budget18 s _ hm (straight_children_length18 G s _)
  intro t ht
  simpa only [ChildProgress18,adjacent,ite_true] using
    (preliminary_straight_progress18 G s _ eligible t ht).2

end
end SmallDiameterColoring.D3C65.Preliminary18
