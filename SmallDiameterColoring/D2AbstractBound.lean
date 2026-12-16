import SmallDiameterColoring.AbstractComplexity

namespace SmallDiameterColoring
namespace Recurrence

noncomputable section

-- This is an ABSTRACT recurrence specification. Relating direct work to
-- the actual search implementation is a separate operational obligation.
inductive Rule (b A : ℝ) : Nat → List Nat → ℝ → Prop
  | leaf (m : Nat) (d : ℝ) (hd : d ≤ A) : Rule b A m [] d
  | b1 (m : Nat) (cs : List Nat) (d : ℝ) (hm : 1 ≤ m) (hd : d ≤ 1)
      (hcount : cs.length ≤ 3)
      (hchildren : ∀ c ∈ cs, c ≤ m ∧ (m : ℝ)^2 ≤ ((m : ℝ)-(c : ℝ))^3) : Rule b A m cs d
  | b2 (m short long : Nat) (ell d : ℝ) (hm : 1 ≤ m) (hd : d ≤ 1)
      (hell : 1 ≤ ell) (hscale : (m : ℝ) ≤ (2 : ℝ)^ell)
      (hs : short+1 ≤ m) (hl : long ≤ m)
      (hdegree : ell^3*(m : ℝ)^2 ≤ 27*((m : ℝ)-(long : ℝ))^3) : Rule b A m [short,long] d
  | final (m : Nat) (cs : List Nat) (d : ℝ) (hm : 1 ≤ m)
      (hd : d ≤ (2 : ℝ)^(b*cubeRoot m))
      (hcount : (cs.length : ℝ) ≤ (2 : ℝ)^(b*cubeRoot m))
      (hchildren : ∀ c ∈ cs, c ≤ m ∧ (m : ℝ) ≤ 32*((m : ℝ)-(c : ℝ))) : Rule b A m cs d

theorem scale_sum {α : Type} (xs : List α) (f : α → ℝ) (A : ℝ) :
    (xs.map (fun x => A*f x)).sum = A*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]

theorem scaled_charge {α : Type} (xs : List α) (f : α → ℝ) (A v d w : ℝ)
    (hA : 1 ≤ A) (hv : 0 ≤ v) (hd : d ≤ v) (hcharge : v+(xs.map f).sum ≤ w) :
    d+(xs.map (fun x => A*f x)).sum ≤ A*w := by
  rw [scale_sum]
  have hvA : v ≤ A*v := le_mul_of_one_le_left hv hA
  have hh := mul_le_mul_of_nonneg_left hcharge (by linarith : 0 ≤ A)
  rw [mul_add] at hh
  linarith

theorem rule_charge (b A C : ℝ) (hb : 0 ≤ b) (hA : 1 ≤ A)
    (hC1 : 27 ≤ C) (hC2 : 96*(b+1) ≤ C)
    (m : Nat) (cs : List Nat) (d : ℝ) (hr : Rule b A m cs d) :
    d+(cs.map (fun c : Nat => A*weight C c)).sum ≤ A*weight C m := by
  cases hr with
  | leaf d hd =>
    simp only [List.map_nil,List.sum_nil,add_zero]
    have hw : (1 : ℝ) ≤ weight C m := Real.one_le_rpow (by norm_num)
      (mul_nonneg (by linarith : 0 ≤ C) (cubeRoot_nonneg m (by positivity)))
    exact hd.trans (le_mul_of_one_le_right (by linarith : 0 ≤ A) hw)
  | b1 cs d hm hd hc hchildren =>
    have hp := b1_node_budget C m (by linarith) (by exact_mod_cast hm)
      (cs.map fun c : Nat => (c : ℝ)) (by simpa only [List.length_map] using hc) (by
        intro c hc
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
        have hh := hchildren k hk
        exact ⟨by positivity,by exact_mod_cast hh.1,hh.2⟩)
    have hbase : 1+(cs.map (fun c : Nat => weight C c)).sum ≤ weight C m := by
      simpa only [List.map_map,Function.comp_def] using hp
    exact scaled_charge cs (fun c : Nat => weight C c) A 1 d _ hA (by norm_num) hd hbase
  | b2 short long ell d hm hd hell hscale hs hl hdegree =>
    have hs' : (short : ℝ)+1 ≤ m := by exact_mod_cast hs
    have hp := b2_node_budget C m ell short long hC1 (by exact_mod_cast hm) hell hscale
      (by positivity) (by linarith) (by positivity) (by exact_mod_cast hl) hdegree
    have hbase : 1+(([short,long] : List Nat).map (fun c : Nat => weight C c)).sum ≤ weight C m := by
      simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using hp
    exact scaled_charge [short,long] (fun c : Nat => weight C c) A 1 d _ hA (by norm_num) hd hbase
  | final cs d hm hd hc hchildren =>
    have hp := final_node_budget b C m hb hC2 (by exact_mod_cast hm)
      (cs.map fun c : Nat => (c : ℝ)) (by simpa only [List.length_map] using hc) (by
        intro c hc
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
        have hh := hchildren k hk
        exact ⟨by positivity,by exact_mod_cast hh.1,hh.2⟩)
    have hbase : (2 : ℝ)^(b*cubeRoot m)+(cs.map (fun c : Nat => weight C c)).sum ≤ weight C m := by
      simpa only [List.map_map,Function.comp_def] using hp
    exact scaled_charge cs (fun c : Nat => weight C c) A ((2 : ℝ)^(b*cubeRoot m)) d _ hA
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hd hbase

theorem abstract_d2_recurrence (b A P : ℝ) (hb : 0 ≤ b) (hA : 1 ≤ A) (hP : 0 ≤ P)
    (T direct : Nat → ℝ) (children : Nat → List Nat)
    (hdecrease : ∀ m, ∀ c ∈ children m, c < m)
    (hrec : ∀ m, T m ≤ P*direct m+((children m).map T).sum)
    (hrules : ∀ m, Rule b A m (children m) (direct m)) :
    ∀ m, T m ≤ P*A*weight (chosenC b) m := by
  have hc1 : 27 ≤ chosenC b := le_max_left _ _
  have hc2 : 96*(b+1) ≤ chosenC b := le_max_right _ _
  have hh := single_polynomial_factor T (fun m => A*weight (chosenC b) m) direct children P hP
    hdecrease hrec (fun m => rule_charge b A (chosenC b) hb hA hc1 hc2 m _ _ (hrules m))
  simpa only [mul_assoc] using hh

theorem abstract_root_complexity (b P : ℝ) (M0 : Nat) (hb : 0 ≤ b) (hP : 0 ≤ P) :
    ∃ B : ℝ, 0 < B ∧ ∀ initial : Nat, ∀ T direct : Nat → ℝ, ∀ children : Nat → List Nat,
      (∀ m, ∀ c ∈ children m, c < m) →
      (∀ m, T m ≤ P*direct m+((children m).map T).sum) →
      (∀ m, Rule b ((3 : ℝ)^D2.smallCutoff initial M0) m (children m) (direct m)) →
      T initial ≤ P*B*weight (chosenC b+2) initial := by
  obtain ⟨B,hB,habs⟩ := small_cases_absorbed M0 (chosenC b)
  refine ⟨B,hB,?_⟩
  intro initial T direct children hdec hrec hrules
  have hh := abstract_d2_recurrence b ((3 : ℝ)^D2.smallCutoff initial M0) P hb
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) hP T direct children hdec hrec hrules initial
  have hab := mul_le_mul_of_nonneg_left (habs initial) hP
  exact hh.trans (by simpa only [mul_assoc] using hab)

end
end Recurrence
end SmallDiameterColoring
