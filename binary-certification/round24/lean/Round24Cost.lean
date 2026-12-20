import Round23Trace
import Mathlib.Computability.TMComputable

namespace SmallDiameterColoring.SIM24
open SIM23 SIM14.HeapControl14

theorem counted_iterate {σ : Type} {f : σ → Option σ} {a b : σ} {t : Nat}
    (h : Counted (fun x y => f x = some y) t a b) :
    (flip bind f)^[t] (some a) = some b := by
  induction h with
  | zero => rfl
  | next s _ ih =>
    rw [Function.iterate_succ_apply]
    exact (congrArg ((flip bind f)^[_]) s).trans ih

theorem iterate_counted {σ : Type} {f : σ → Option σ} {a b : σ} {t : Nat}
    (h : (flip bind f)^[t] (some a) = some b) :
    Counted (fun x y => f x = some y) t a b := by
  induction t generalizing a with
  | zero =>
    change some a = some b at h
    cases Option.some.inj h
    exact .zero _
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind f)^[t] (f a) = some b at h
    cases he : f a with
    | none =>
      rw [he] at h
      have fixed : Function.IsFixedPt (flip bind f) none := rfl
      rw [fixed.iterate t] at h
      contradiction
    | some middle =>
      rw [he] at h
      exact .next he (ih h)

-- Boot, simulation and serialisation must all be traces of one fixed machine.
-- The natural indices denote actual transitions of its deterministic step.
theorem fintm2_paid_composition (tm : Turing.FinTM2)
    {p : SIM14.Program} {cw T L A k bootCost emitCost : Nat} {a b : Config}
    {R : Config → Turing.TM2.Cfg tm.Γ tm.Λ tm.σ → Prop}
    (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁))
    (length_eq : L = input.length)
    (run : Runs p cw T a b)
    (boot : ∃ first, R a first ∧
      Nonempty (Turing.EvalsToInTime tm.step (Turing.initList tm input) (some first) bootCost))
    (local_run : ∀ {src dst spent c first},
      Runs p cw spent a src → spent+c ≤ T → step p cw src = some (dst,c) →
      R src first → ∃ last, R dst last ∧
        Nonempty (Turing.EvalsToInTime tm.step first (some last) (A*(T+L+1)^k*c)))
    (emit : ∀ last, R b last → Nonempty
      (Turing.EvalsToInTime tm.step last (some (Turing.haltList tm output)) emitCost)) :
    Nonempty (Turing.TM2OutputsInTime tm input (some output)
      (bootCost + A*(T+input.length+1)^(k+1) + emitCost)) := by
  obtain ⟨first, encoded, ⟨bootRun⟩⟩ := boot
  obtain ⟨last,ticks,finished,mid,hcost⟩ :=
    priced_run_simulation_prefix (S := fun x y => tm.step x = some y) run L A k
      (fun pre enough transition curr => by
        obtain ⟨next,rep,⟨trace⟩⟩ := local_run pre enough transition curr
        exact ⟨next,trace.steps,rep,iterate_counted trace.evals_in_steps,trace.steps_le_m⟩) encoded
  obtain ⟨emitRun⟩ := emit last finished
  have midRun : Turing.EvalsToInTime tm.step first (some last) (A*(T+L+1)^(k+1)) :=
    ⟨⟨ticks, counted_iterate mid⟩,hcost⟩
  have combined := Turing.EvalsToInTime.trans tm.step _ _ _ _ _
    (Turing.EvalsToInTime.trans tm.step _ _ _ _ _ bootRun midRun) emitRun
  exact ⟨by simpa only [Turing.TM2OutputsInTime, Option.map_some, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc, length_eq] using combined⟩

theorem finite_time_raise {tm : Turing.FinTM2} {input : List (tm.Γ tm.k₀)}
    {output : Option (List (tm.Γ tm.k₁))} {t u : Nat}
    (run : Nonempty (Turing.TM2OutputsInTime tm input output t)) (bound : t ≤ u) :
    Nonempty (Turing.TM2OutputsInTime tm input output u) := by
  obtain ⟨trace⟩ := run
  exact ⟨⟨trace.toEvalsTo,trace.steps_le_m.trans bound⟩⟩

-- Convert a bound on the RAM execution suffix into the complete count. The
-- import/export budgets are used once and T may already include a RAM boot.
theorem finite_global_budget {tm : Turing.FinTM2} {input : List (tm.Γ tm.k₀)}
    {output : Option (List (tm.Γ tm.k₁))}
    {q T boot run emit A A₀ A₁ k k₀ k₁ : Nat}
    (clock : Nonempty (Turing.TM2OutputsInTime tm input output (boot+run+emit)))
    (ram : q ≤ T)
    (bt : boot ≤ A₀*(T+input.length+1)^k₀)
    (rt : run ≤ A*(q+input.length+1)^(k+1))
    (et : emit ≤ A₁*(T+input.length+1)^k₁) :
    Nonempty (Turing.TM2OutputsInTime tm input output
      ((A₀+A+A₁)*(T+input.length+1)^(max (max k₀ (k+1)) k₁))) := by
  let S := T+input.length+1
  let c := max (max k₀ (k+1)) k₁
  have hS : 1 ≤ S := by omega
  have b₀ : boot ≤ A₀*S^c := bt.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS
      ((le_max_left k₀ (k+1)).trans (le_max_left (max k₀ (k+1)) k₁))))
  have b₁ : run ≤ A*S^c := by
    apply rt.trans
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (show q+input.length+1 ≤ S by dsimp [S]; omega) _).trans
      (Nat.pow_le_pow_right hS
        ((le_max_right k₀ (k+1)).trans (le_max_left (max k₀ (k+1)) k₁)))
  have b₂ : emit ≤ A₁*S^c := et.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS (le_max_right (max k₀ (k+1)) k₁)))
  apply finite_time_raise clock
  change _ ≤ (A₀+A+A₁)*S^c
  rw [Nat.add_mul,Nat.add_mul]
  omega

-- On the arithmetic-expanded route, the first overhead happens once,
-- between the complete ordinary and Boolean-pointer executions.
theorem absorb_expanded_pointer_budget {A C F T U L k : Nat}
    (expansion : U ≤ C*(L+F*T+1)^60) :
    A*(U+L+1)^k ≤ A*(C*(F+1)^60+1)^k*(T+L+1)^(60*k) := by
  let S := T+L+1
  have base : L+F*T+1 ≤ (F+1)*S := by
    dsimp [S]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
    omega
  have hp : (L+F*T+1)^60 ≤ (F+1)^60*S^60 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left base 60
  have hU := expansion.trans (Nat.mul_le_mul_left C hp)
  have hS : L+1 ≤ S^60 := by
    have leS : L+1 ≤ S := by dsimp [S]; omega
    exact leS.trans (Nat.le_pow (by decide))
  have sum : U+L+1 ≤ (C*(F+1)^60+1)*S^60 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] 
    omega
  have raised := Nat.mul_le_mul_left A (Nat.pow_le_pow_left sum k)
  rw [mul_pow, ←pow_mul, ←Nat.mul_assoc] at raised
  exact raised

#print axioms counted_iterate
#print axioms iterate_counted
#print axioms fintm2_paid_composition
#print axioms finite_global_budget
#print axioms absorb_expanded_pointer_budget

end SmallDiameterColoring.SIM24
