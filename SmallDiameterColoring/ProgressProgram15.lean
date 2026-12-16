import SmallDiameterColoring.PinProgram15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

def progressCompare : Expr :=
  .bin .le (.bin .add (.bin .mul (.lit 32) (.var 0)) (.var 1)) (.bin .mul (.lit 32) (.var 1))

def progressFinish : Expr := .ite (.var 2) (.lit 0) progressCompare

theorem progress_finish_execution (p : Program) (a b n : Nat) (r : Bool) (tail : List Value)
    (ha : a≤n) (hb : b≤n) :
    BoundedRun p ([.nat b,.nat a,boolVal r]++tail) progressFinish
      (boolVal (!r && decide (32*b+a≤32*a))) (50+4*scalarCeiling (33*n+33)) := by
  let env : List Value := [.nat b,.nat a,boolVal r]++tail
  have h32 : (32:Nat).size=6 := by simpa using Nat.size_pow (n := 5)
  have hmb : Eval p env (.bin .mul (.lit 32) (.var 0)) (.nat (32*b))
      (8+scalarCost .mul 32 b) := by
    simpa only [evalOp,h32] using Eval.bin BinOp.mul (Eval.lit (p := p) env 32)
      (Eval.var (p := p) (env := env) (i := 0) rfl)
  have hma : Eval p env (.bin .mul (.lit 32) (.var 1)) (.nat (32*a))
      (9+scalarCost .mul 32 a) := by
    simpa only [evalOp,h32] using Eval.bin BinOp.mul (Eval.lit (p := p) env 32)
      (Eval.var (p := p) (env := env) (i := 1) rfl)
  have hadd := Eval.bin BinOp.add hmb (Eval.var (p := p) (env := env) (i := 1) rfl)
  simp only [evalOp] at hadd
  have hcmp := Eval.bin BinOp.le hadd hma
  have ecmp : .nat (evalOp .le (32*b+a) (32*a))=boolVal (decide (32*b+a≤32*a)) := by simp [evalOp,boolVal]
  rw [ecmp] at hcmp
  have h1 : scalarCost .mul 32 b≤scalarCeiling (33*n+33) := by
    apply scalarCost_bound BinOp.mul 32 b (33*n+35) <;> (try simp only [evalOp]) <;> omega
  have h2 : scalarCost .mul 32 a≤scalarCeiling (33*n+33) := by
    apply scalarCost_bound BinOp.mul 32 a (33*n+35) <;> (try simp only [evalOp]) <;> omega
  have h3 : scalarCost .add (32*b) a≤scalarCeiling (33*n+33) := by
    apply scalarCost_bound BinOp.add (32*b) a (33*n+35) <;> (try simp only [evalOp]) <;> omega
  have h4 : scalarCost .le (32*b+a) (32*a)≤scalarCeiling (33*n+33) := by
    apply scalarCost_bound BinOp.le (32*b+a) (32*a) (33*n+35)
    · omega
    · omega
    · simp only [evalOp]; split <;> omega
  cases r with
  | false =>
    have hr : Eval p env (.var 2) (.nat 0) 3 := Eval.var rfl
    have h := Eval.ite_zero (yes := .lit 0) hr hcmp
    refine ⟨3+(8+scalarCost .mul 32 b+2+scalarCost .add (32*b) a+
      (9+scalarCost .mul 32 a)+scalarCost .le (32*b+a) (32*a))+1,?_,?_⟩
    · simpa only [progressFinish,progressCompare,env,Bool.not_false,Bool.true_and] using h
    · omega
  | true =>
    have hr : Eval p env (.var 2) (.nat 1) 3 := Eval.var rfl
    have h := Eval.ite_pos (no := progressCompare) (by decide : (1:Nat)≠0) hr (Eval.lit (p := p) env 0)
    refine ⟨6,?_,?_⟩
    · simpa only [progressFinish,env,Bool.not_true,Bool.false_and,boolVal,ite_false,
        Bool.false_eq_true,ite_true,Nat.size_one,Nat.size_zero] using h
    · omega

def progressBody : Expr :=
  .letE (.call 12 [.var 1,.var 2])
    (.letE (.call 15 [.var 1,.var 3])
      (.letE (.call 15 [.var 3,.var 4]) progressFinish))

def progressFactor (p : Program) (n : Nat) : Nat :=
  rejectFactor p n+2*muTime p n+4*scalarCeiling (33*n+33)+3*p.length+100

theorem progress_body_execution (p : Program) (h0 : lookup p 0=some memPairBody)
    (h10 : lookup p 10=some emptyAtBody) (h11 : lookup p 11=some emptyScanBody)
    (h12 : lookup p 12=some rejectBody) (h14 : lookup p 14=some muScanBody)
    (h15 : lookup p 15=some muBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    {n : Nat} (s t : Exec.State n) (hs : s.length≤3*n) (ht : t.length≤3*n) :
    BoundedRun p [stateVal s,stateVal t,.nat n] progressBody (boolVal (Sampling.progressC s t).1)
      (progressFactor p n*(Sampling.progressC s t).2) := by
  obtain ⟨tr,hr,hR⟩ := reject_source_execution p h0 h10 h11 h100 h101 t
  obtain ⟨ta,ha,hA⟩ := mu_source_execution p h0 h14 h100 h101 s hs
  obtain ⟨tb,hb,hB⟩ := mu_source_execution p h0 h14 h100 h101 t ht
  have haN : (Exec.muC s).1≤n := by rw [(Exec.muC_spec _).1]; exact D2.mu_le_vertices s
  have hbN : (Exec.muC t).1≤n := by rw [(Exec.muC_spec _).1]; exact D2.mu_le_vertices t
  obtain ⟨tf,hf,hF⟩ := progress_finish_execution p (Exec.muC s).1 (Exec.muC t).1 n (Exec.rejectC t).1
    [stateVal s,stateVal t,.nat n] haN hbN
  let env0 := [stateVal s,stateVal t,.nat n]
  let env1 := boolVal (Exec.rejectC t).1::env0
  let env2 := Value.nat (Exec.muC s).1::env1
  have argsR : Evals p env0 [.var 1,.var 2] [stateVal t,.nat n] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runR := Eval.call argsR h12 hr
  have argsA : Evals p env1 [.var 1,.var 3] [stateVal s,.nat n] 9 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runA := Eval.call argsA h15 ha
  have argsB : Evals p env2 [.var 3,.var 4] [stateVal t,.nat n] 12 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runB := Eval.call argsB h15 hb
  have hall := Eval.letE runR (Eval.letE runA (Eval.letE runB hf))
  refine ⟨8+tr+p.length+1+(9+ta+p.length+1+(12+tb+p.length+1+tf+1)+1)+1,?_,?_⟩
  · simpa only [progressBody,env0,env1,env2,Sampling.progressC] using hall
  · have hRc : (Exec.rejectC t).2≤(Sampling.progressC s t).2 := by simp only [Sampling.progressC]; omega
    have hpos : 1≤(Sampling.progressC s t).2 := by simp only [Sampling.progressC]; omega
    have hrr := Nat.mul_le_mul_left (rejectFactor p n) hRc
    have hrest := Nat.mul_le_mul_left (2*muTime p n+4*scalarCeiling (33*n+33)+3*p.length+100) hpos
    unfold progressFactor
    nlinarith

end SmallDiameterColoring.SIM14.Family15
