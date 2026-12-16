import SmallDiameterColoring.C65GainReductionRAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.SAT SIM14.Propagation Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gainSATCoefficient20 : Nat := 1000000000000*(gainTerminalProgram20.length+1)+
  2*100000000*(gainTerminalProgram20.length+1)*100000001^2+3*gainTerminalProgram20.length+100

theorem gain_terminal_assignment_execution20 {n : Nat} (s : Flat19 n) (hs : s.domains.length≤3*n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (ht : s.tables.length≤9*n*n) :
    ∃ticks,Eval gainTerminalProgram20 [.nat n,stateVal s.domains,pairsVal s.tables] gainTerminalBody20
      (terminalOptionVal15 (terminalData20 s)) ticks ∧ ticks≤gainSATCoefficient20*(n+10)^26 := by
  let p:=gainTerminalProgram20
  let f:=reduceGain (decode19 s)
  let canonical:=TwoSAT.canonicalC f
  let solved:=TwoSAT.solveFirstOrderC n canonical.1
  let K:=100000000*(p.length+1)*(n+10)^8
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables]
  let env1:=formulaVal f::env0
  let env2:=formulaVal canonical.1::env1
  let env3:=assignmentOptionVal15 solved.1::env2
  obtain ⟨tr,reduced,rCost⟩:=gain_reduction_execution20 s hs bound ht
  obtain ⟨tc,can,cCost⟩:=canonical_source_execution15 p rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl n f
  obtain ⟨ts,sat,sCost⟩:=solve_source_execution15 p gain_terminal_code20.sat n canonical.1
  have rArgs : Evals p env0 [.var 0,.var 1,.var 2] [.nat n,stateVal s.domains,pairsVal s.tables] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have callReduce:=Eval.call rArgs (show lookup p 9613=some gainReduceBody20 from rfl) reduced
  have cArgs : Evals p env1 [.var 0,.var 1] [formulaVal f,.nat n] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have callCan:=Eval.call cArgs (show lookup p 171=some canonicalBody15 from rfl) can
  have sArgs : Evals p env2 [.var 0,.var 2] [formulaVal canonical.1,.nat n] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have callSat:=Eval.call sArgs (show lookup p 172=some solveBody15 from rfl) sat
  have dataEq : terminalData20 s=solved.1.map (fun a => TwoSAT.TerminalColorData.mk s.domains a) := rfl
  have post : ∃t,Eval p env3 (.ite (.isnil (.var 0)) .nil (.pair (.pair (.var 4) (.fst (.var 0))) .nil))
      (terminalOptionVal15 (terminalData20 s)) t ∧ t≤13 := by
    cases answer:solved.1 with
    | none =>
      have test : Eval p env3 (.isnil (.var 0)) (.nat 1) 2 := by
        simpa only [env3,answer,assignmentOptionVal15] using Eval.isnil_nil
          (Eval.var (p:=p) (env:=[Value.nil]++env2) (i:=0) rfl)
      refine ⟨5,?_,by omega⟩
      simpa only [dataEq,answer,Option.map_none,terminalOptionVal15,Nat.size_one] using
        (Eval.ite_pos (no:=.pair (.pair (.var 4) (.fst (.var 0))) .nil) (by decide : (1:Nat)≠0) test (Eval.nil env3))
    | some a =>
      have test : Eval p env3 (.isnil (.var 0)) (.nat 0) 2 := by
        simpa only [env3,answer,assignmentOptionVal15] using Eval.isnil_pair
          (Eval.var (p:=p) (env:=[Value.pair (assignmentVal a) .nil]++env2) (i:=0) rfl)
      have returned : Eval p env3 (.pair (.pair (.var 4) (.fst (.var 0))) .nil)
          (terminalOptionVal15 (some (TwoSAT.TerminalColorData.mk s.domains a))) 10 := by
        have head : Eval p env3 (.var 0) (.pair (assignmentVal a) .nil) 1 := by simpa only [env3,answer,assignmentOptionVal15] using (Eval.var (p:=p) (env:=env3) (i:=0) rfl)
        exact Eval.pair (Eval.pair (Eval.var rfl) (Eval.fst head)) (Eval.nil _)
      refine ⟨13,?_,le_rfl⟩
      simpa only [dataEq,answer,Option.map_some] using
        Eval.ite_zero (yes:=.nil) test returned
  obtain ⟨tp,post,pCost⟩:=post
  have run:=Eval.letE callReduce (Eval.letE callCan (Eval.letE callSat post))
  refine ⟨(10+tr+p.length+1)+((6+tc+p.length+1)+((7+ts+p.length+1)+tp+1)+1)+1,run,?_⟩
  have canonFactor : canonicalFactor15 p n≤K := by
    have upper:=canonicalFactor_upper15 p (le_refl n)
    have coeff : canonicalUpper15 p n≤solverCoefficient15 p n := by unfold solverCoefficient15;omega
    exact (upper.trans coeff).trans (solverCoefficient_polynomial15 p n)
  have totalCost:=terminalSATC_polynomial (decode19 s)
  have q : canonical.2+solved.2+1≤100000000*(n+2)^9 := totalCost
  have power : 1≤(n+10)^9 := Nat.one_le_pow _ _ (by omega)
  have monotone : (n+2)^9≤(n+10)^9 := Nat.pow_le_pow_left (by omega) 9
  have big : canonical.2+solved.2+2≤100000001*(n+10)^9 := by nlinarith
  have cPaid : tc≤K*(canonical.2+solved.2+2)^2 := by
    apply cCost.trans
    apply Nat.mul_le_mul canonFactor
    nlinarith
  have sPaid : ts≤K*(canonical.2+solved.2+2)^2 := by
    apply sCost.trans
    apply Nat.mul_le_mul_left
    nlinarith
  have square:=Nat.pow_le_pow_left big 2
  have cBound:=cPaid.trans (Nat.mul_le_mul_left K square)
  have sBound:=sPaid.trans (Nat.mul_le_mul_left K square)
  have exactP : K*(100000001*(n+10)^9)^2=100000000*(p.length+1)*100000001^2*(n+10)^26 := by dsimp [K];ring
  rw [exactP] at cBound sBound
  have rPower : (n+10)^10≤(n+10)^26:=Nat.pow_le_pow_right (by omega) (by decide)
  have rBound:=rCost.trans (Nat.mul_le_mul_left (1000000000000*(p.length+1)) rPower)
  have one : 1≤(n+10)^26:=Nat.one_le_pow _ _ (by omega)
  have extra : 3*p.length+100≤(3*p.length+100)*(n+10)^26 := Nat.le_mul_of_pos_right _ (by omega)
  unfold gainSATCoefficient20
  dsimp only [p] at rBound cBound sBound extra ⊢
  nlinarith

end SmallDiameterColoring.D3C65.Gain.Physical20
