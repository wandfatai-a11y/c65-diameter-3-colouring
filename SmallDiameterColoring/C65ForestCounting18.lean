import SmallDiameterColoring.C65TreeCounting18

namespace SmallDiameterColoring.D3C65.Controller18
open Exec Analysis18

def splits18 {n : Nat} : PhaseTree18 n → Nat
  | .rejected _ | .exit _ => 0
  | .step _ _ _ l r => 1+splits18 l+splits18 r

def forestVisits18 {n : Nat} (trees : List (PhaseTree18 n)) : Nat :=
  (trees.map fun t => t.addresses.length).sum

def forestAttempts18 {n : Nat} (trees : List (PhaseTree18 n)) : Nat :=
  2*(trees.map splits18).sum

theorem tree_all_nodes18 {n : Nat} (t : PhaseTree18 n) :
    t.addresses.length=2*splits18 t+1 := by
  induction t with
  | rejected s => simp [PhaseTree18.addresses,splits18]
  | exit s => simp [PhaseTree18.addresses,splits18]
  | step s v c l r ihl ihr =>
    simp only [PhaseTree18.addresses,List.length_cons,List.length_append,List.length_map,splits18]
    omega

theorem tree_exit_count18 {n : Nat} (t : PhaseTree18 n) : t.exits.length≤splits18 t+1 := by
  induction t with
  | rejected s => simp [PhaseTree18.exits,splits18]
  | exit s => simp [PhaseTree18.exits,splits18]
  | step s v c l r ihl ihr =>
    simp only [PhaseTree18.exits,List.length_append,splits18]
    omega

theorem forest_visits_attempts18 {n : Nat} (trees : List (PhaseTree18 n)) :
    forestVisits18 trees=trees.length+forestAttempts18 trees := by
  induction trees with
  | nil => simp [forestVisits18,forestAttempts18]
  | cons t ts ih =>
    simp only [forestVisits18,List.map_cons,List.sum_cons,List.length_cons,forestAttempts18] at ih ⊢
    rw [tree_all_nodes18]
    omega

theorem tree_uniform_count18 {n q m : Nat} {t : PhaseTree18 n}
    (hq : 0<q) (hp : ProgressTree18 q t) (proper : RejectLeaves18 t)
    (hm : mu t.state≤m) : t.addresses.length≤(m+2)^(6144*m/q+3) := by
  have localBound := actual_tree_trace_bound18 hq hp proper
  have exp : 6144*mu t.state/q+3≤6144*m/q+3 := by
    have h := Nat.div_le_div_right (c:=q) (Nat.mul_le_mul_left 6144 hm)
    omega
  calc
    _≤(mu t.state+2)^(6144*mu t.state/q+3) := localBound
    _≤(m+2)^(6144*mu t.state/q+3) := Nat.pow_le_pow_left (by omega) _
    _≤_ := Nat.pow_le_pow_right (by omega) exp

theorem forest_uniform_count18 {n : Nat} (trees : List (PhaseTree18 n)) (m q : Nat)
    (hq : 0<q)
    (cert : ∀t∈trees,ProgressTree18 q t ∧ RejectLeaves18 t ∧ mu t.state≤m) :
    forestVisits18 trees≤trees.length*(m+2)^(6144*m/q+3) := by
  induction trees with
  | nil => simp [forestVisits18]
  | cons t ts ih =>
    have h := cert t (by simp)
    have bound := tree_uniform_count18 hq h.1 h.2.1 h.2.2
    have rest := ih (by intro u hu; exact cert u (by simp [hu]))
    simp only [forestVisits18,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at rest ⊢
    omega

theorem forest_sample_count18 {n : Nat} (trees : List (PhaseTree18 n)) (m q j : Nat)
    (hq : 0<q) (guesses : trees.length≤3^j)
    (cert : ∀t∈trees,ProgressTree18 q t ∧ RejectLeaves18 t ∧ mu t.state≤m) :
    forestVisits18 trees≤traceEnvelope18 m q j := by
  exact (forest_uniform_count18 trees m q hq cert).trans
    (Nat.mul_le_mul_right _ guesses)

theorem forest_sample_subexponential18 {n : Nat} (trees : List (PhaseTree18 n)) (m j : Nat)
    (hm : 0<m) (hj : 4*j≤SmallDiameterColoring.C65.Parameters17.q 32 m) (guesses : trees.length≤3^j)
    (cert : ∀t∈trees,ProgressTree18 (SmallDiameterColoring.C65.Parameters17.q 32 m) t ∧
      RejectLeaves18 t ∧ mu t.state≤m) :
    (forestVisits18 trees:ℝ)≤(2:ℝ)^(phaseExponent18*SmallDiameterColoring.D3C65.Analysis.psi m) := by
  have count := forest_sample_count18 trees m _ j (SmallDiameterColoring.C65.Parameters17.q_pos (by norm_num) m) guesses cert
  have cast : (forestVisits18 trees:ℝ)≤(traceEnvelope18 m (SmallDiameterColoring.C65.Parameters17.q 32 m) j:ℝ) := by exact_mod_cast count
  exact cast.trans (trace_envelope_subexponential18 hm hj)

end SmallDiameterColoring.D3C65.Controller18
