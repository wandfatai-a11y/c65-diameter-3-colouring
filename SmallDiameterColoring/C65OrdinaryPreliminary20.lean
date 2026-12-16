import SmallDiameterColoring.C65OrdinaryStraight20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec Preliminary18 Parameters18 SIM14 SIM14.Propagation SIM14.Catalog20
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def preliminaryTrialBody20 : Expr := .letE (.call 9343 [.var 0,.var 1,.var 2])
  (.ite (.isnil (.var 0)) .nil
    (.pair (.pair (.fst (.var 0)) (.call 9344 [.var 1,.var 2,.fst (.var 0),.var 3])) .nil))
def preliminaryTrialProgram20 : Program := straightProgram20++[(9346,preliminaryTrialBody20)]
def preliminaryTrialValue20 {n : Nat} (G : EGraph n) (s : State n) : Value :=
  match select18 G s with
  | none => .nil
  | some r => .pair (.pair (choiceVal20 r) (statesVal15 (straightChildren18 G s r))) .nil

def preliminaryTrialTime20 (n L edges m : Nat) : Nat :=
  (preliminaryTrialProgram20.length+1)*
    (computedSelectorTime20 parameterProgram20 n L edges m+straightTime20 straightProgram20 n L)+
    3*preliminaryTrialProgram20.length+100

theorem preliminary_trial_closed_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun preliminaryTrialProgram20 [edgesVal G,stateVal s,.nat n] preliminaryTrialBody20
      (preliminaryTrialValue20 G s) (preliminaryTrialTime20 n s.length G.edges.length (mu s)) := by
  let P := preliminaryTrialProgram20
  have code : PreservesLookup20 parameterProgram20 P := by
    intro label body h
    exact append_preserves_lookup20 straightProgram20 [(9346,preliminaryTrialBody20)] label body
      (append_preserves_lookup20 parameterProgram20 straightEntries20 label body h)
  obtain ⟨t,run,bound⟩ := parameterized_selector_closed_eval20 G s hs he
  obtain ⟨u,translated,paid⟩ := eval_transport20 code run
  have args : Evals P [edgesVal G,stateVal s,.nat n] [.var 0,.var 1,.var 2]
      [edgesVal G,stateVal s,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have call := Eval.call args (rfl : lookup P 9343=some computedSelectorBody20) translated
  cases found : select18 G s with
  | none =>
    rw [found] at call
    let env : List Value := [.nil,edgesVal G,stateVal s,.nat n]
    have isNil : Eval P env (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have finish := Eval.ite_pos (no := Expr.pair (.pair (.fst (.var 0))
      (.call 9344 [.var 1,.var 2,.fst (.var 0),.var 3])) .nil) (by decide : (1:Nat)≠0) isNil (Eval.nil env)
    refine ⟨10+u+P.length+1+(2+1+(1:Nat).size+1)+1,?_,?_⟩
    · simpa only [preliminaryTrialBody20,preliminaryTrialValue20,found] using Eval.letE call finish
    · have charged := paid.trans (Nat.mul_le_mul_left (P.length+1) bound)
      unfold preliminaryTrialTime20
      dsimp only [P] at charged ⊢
      simp only [Nat.size_one]
      nlinarith
  | some r =>
    rw [found] at call
    obtain ⟨tb,branches,bb⟩ := straight_closed_eval20 G s hs he r
    obtain ⟨ub,linked,chargedB⟩ := eval_append20 [(9346,preliminaryTrialBody20)] branches
    let env : List Value := [choiceOptionVal20 (some r),edgesVal G,stateVal s,.nat n]
    have argsB : Evals P env [.var 1,.var 2,.fst (.var 0),.var 3]
        [edgesVal G,stateVal s,choiceVal20 r,.nat n] 16 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl))
        (Evals.cons (Eval.var rfl) (Evals.nil _))))
    have callB := Eval.call argsB (rfl : lookup P 9344=some straightBody20) linked
    have isNil : Eval P env (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have output := Eval.pair (Eval.pair (Eval.fst (Eval.var (p := P)
      (rfl : env[0]?=some (.pair (choiceVal20 r) .nil)))) callB) (Eval.nil env)
    have finish := Eval.ite_zero (yes := Expr.nil) isNil output
    have full := Eval.letE call finish
    refine ⟨10+u+P.length+1+(2+(0+1+1+(16+ub+P.length+1)+1+1+1)+1)+1,?_,?_⟩
    · simpa only [preliminaryTrialBody20,preliminaryTrialValue20,found] using full
    · have charged := paid.trans (Nat.mul_le_mul_left (P.length+1) bound)
      have branchesBound := chargedB.trans (Nat.mul_le_mul_left (P.length+1) bb)
      unfold preliminaryTrialTime20
      dsimp only [P] at charged branchesBound ⊢
      nlinarith

end SmallDiameterColoring.D3C65.Ordinary20
