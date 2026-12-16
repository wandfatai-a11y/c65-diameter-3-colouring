import SmallDiameterColoring.SATSolver15

namespace SmallDiameterColoring.SIM14.SAT

open Arithmetic

set_option maxHeartbeats 4000000

-- The coefficient is fixed at the INITIAL variable bound N throughout every
-- recursive stage. It is not multiplied again at recursive calls.
def canonicalUpper15 (p : Program) (N : Nat) : Nat :=
  (N+1)^2*(3*p.length+50+2*scalarCeiling N)+literalsTime15 p N+2*p.length+20+
  crossTime15 p (2+2*N) (2+2*N)+3*p.length+21+filterFactor15 p N

def solverCoefficient15 (p : Program) (N : Nat) : Nat :=
  eliminationFactor15 p N+canonicalUpper15 p N+pivotFactor p N+satisfiesFactor p N+
  (5*p.length+100+2*scalarCeiling (N+1))+(p.length+30+scalarCeiling 0)+1

theorem factor_mono15 (p : Program) {n N : Nat} (h : n≤N) :
    eliminationFactor15 p n≤eliminationFactor15 p N ∧
    pivotFactor p n≤pivotFactor p N ∧ satisfiesFactor p n≤satisfiesFactor p N ∧
    filterFactor15 p n≤filterFactor15 p N := by
  have h0 := scalarCeiling_mono n N h
  have h2 := scalarCeiling_mono (n+2) (N+2) (by omega)
  simp only [eliminationFactor15,partitionFactor15,positiveFactor,splitBudget,lowerBudget,
    pivotFactor,atomsFactor,atomFactor,satisfiesFactor,clauseFactor,filterFactor15,
    clauseEqualityBudget15,equalityBudget15]
  omega

theorem canonicalFactor_upper15 (p : Program) {n N : Nat} (h : n≤N) :
    canonicalFactor15 p n≤canonicalUpper15 p N := by
  have h0 := scalarCeiling_mono n N h
  have hr := rangeTime_bound p n
  have hrb : (n+1)^2*(3*p.length+50+2*scalarCeiling n)≤
      (N+1)^2*(3*p.length+50+2*scalarCeiling N) := by gcongr
  have hl : literalsTime15 p n≤literalsTime15 p N := by unfold literalsTime15; gcongr
  have hc := crossTime_mono15 p (show 2+2*n≤2+2*N by omega) (show 2+2*n≤2+2*N by omega)
  have hf := (factor_mono15 p h).2.2.2
  unfold canonicalFactor15 atomUniverseTime15 canonicalUpper15
  omega

theorem solverCoefficient_polynomial15 (p : Program) (N : Nat) :
    solverCoefficient15 p N≤100000000*(p.length+1)*(N+10)^8 := by
  simp only [solverCoefficient15,canonicalUpper15,eliminationFactor15,partitionFactor15,
    positiveFactor,splitBudget,lowerBudget,pivotFactor,atomsFactor,atomFactor,satisfiesFactor,
    clauseFactor,filterFactor15,clauseEqualityBudget15,equalityBudget15,literalsTime15,
    crossTime15,crossRowTime15,appendTime,scalarCeiling]
  ring_nf
  omega

theorem solverBudget_source_bound15 (p : Program) (N : Nat) :
    ∀ (n : Nat) (f : TwoSAT.Formula n), n≤N →
      solverBudget15 p n f≤solverCoefficient15 p N*((TwoSAT.solveFirstOrderC n f).2+1)^2 := by
  let K := solverCoefficient15 p N
  have hbase : p.length+30+scalarCeiling 0≤K := by dsimp [K,solverCoefficient15]; omega
  have hdirect : 5*p.length+100+2*scalarCeiling (N+1)≤K := by dsimp [K,solverCoefficient15]; omega
  have hsat : satisfiesFactor p N≤K := by dsimp [K,solverCoefficient15]; omega
  have helim : eliminationFactor15 p N≤K := by dsimp [K,solverCoefficient15]; omega
  have hcan : canonicalUpper15 p N≤K := by dsimp [K,solverCoefficient15]; omega
  have hpiv : pivotFactor p N≤K := by dsimp [K,solverCoefficient15]; omega
  intro n
  induction n with
  | zero =>
    intro f hn
    have hs := satisfiesTime_source_bound p TwoSAT.AssignmentData.nil f
    have hsm := (factor_mono15 p (show 0≤N by omega)).2.2.1
    have hst : satisfiesTime p TwoSAT.AssignmentData.nil f≤K*(TwoSAT.satisfiesDataC TwoSAT.AssignmentData.nil f).2 :=
      hs.trans (Nat.mul_le_mul_right _ (hsm.trans hsat))
    have hsq : (TwoSAT.satisfiesDataC TwoSAT.AssignmentData.nil f).2+1≤
        ((TwoSAT.satisfiesDataC TwoSAT.AssignmentData.nil f).2+3)^2 := by nlinarith
    have hb : solverBudget15 p 0 f≤K*((TwoSAT.satisfiesDataC TwoSAT.AssignmentData.nil f).2+1) := by
      unfold solverBudget15
      nlinarith
    have hbig := hb.trans (Nat.mul_le_mul_left K hsq)
    cases ht : (TwoSAT.satisfiesDataC TwoSAT.AssignmentData.nil f).1 <;>
      simpa only [TwoSAT.solveFirstOrderC,ht,if_false,if_true,Bool.false_eq_true,Nat.add_assoc] using hbig
  | succ n ih =>
    intro f hn
    let e := TwoSAT.eliminateC f
    let c := TwoSAT.canonicalC e.1
    let child := TwoSAT.solveFirstOrderC n c.1
    have hn' : n≤N := by omega
    have heBudget := eliminationBudget_polynomial15 p n f.length
    have heLen := eliminate_source_lower15 f
    have heFactor := (factor_mono15 p hn').1
    have he1 : eliminationBudget15 p n f.length≤K*(e.2+1)^2 := by
      apply heBudget.trans
      exact Nat.mul_le_mul (heFactor.trans helim) (Nat.pow_le_pow_left (by dsimp [e]; omega) 2)
    have hcFactor : canonicalFactor15 p n≤K := (canonicalFactor_upper15 p hn').trans hcan
    have hc1 : canonicalFactor15 p n*(c.2+1)≤K*(c.2+1)^2 := by
      apply Nat.mul_le_mul hcFactor
      nlinarith
    have hr1 : solverBudget15 p n c.1≤K*(child.2+1)^2 := ih c.1 hn'
    have hd : 5*p.length+100+2*scalarCeiling (n+1)≤K := by
      have hs := scalarCeiling_mono (n+1) (N+1) (by omega)
      omega
    cases hh : child.1 with
    | none =>
      have hsum : (e.2+1)^2+(c.2+1)^2+(child.2+1)^2+1≤(e.2+c.2+child.2+4)^2 := by
        ring_nf
        omega
      have hb : solverBudget15 p (n+1) f≤K*((e.2+1)^2+(c.2+1)^2+(child.2+1)^2+1) := by
        simp only [solverBudget15]
        change eliminationBudget15 p n f.length+canonicalFactor15 p n*(c.2+1)+solverBudget15 p n c.1+
          (match child.1 with | none => 0 | some a => pivotFactor p n*(TwoSAT.pickPivotDataC f a).2)+
          5*p.length+100+2*scalarCeiling (n+1)≤_
        rw [hh]
        dsimp only
        nlinarith only [he1,hc1,hr1,hd]
      have hbig := hb.trans (Nat.mul_le_mul_left K hsum)
      have hh' : (TwoSAT.solveFirstOrderC n (TwoSAT.canonicalC (TwoSAT.eliminateC f).1).1).1=none := hh
      simpa only [TwoSAT.solveFirstOrderC,hh',e,c,child,Nat.add_assoc] using hbig
    | some a =>
      have hpf := (factor_mono15 p hn').2.1
      have hp1 : pivotFactor p n*(TwoSAT.pickPivotDataC f a).2≤K*((TwoSAT.pickPivotDataC f a).2+1)^2 := by
        apply Nat.mul_le_mul (hpf.trans hpiv)
        nlinarith
      have hsum : (e.2+1)^2+(c.2+1)^2+(child.2+1)^2+((TwoSAT.pickPivotDataC f a).2+1)^2+1≤
          (e.2+c.2+child.2+(TwoSAT.pickPivotDataC f a).2+6)^2 := by
        ring_nf
        omega
      have hb : solverBudget15 p (n+1) f≤K*((e.2+1)^2+(c.2+1)^2+(child.2+1)^2+
          ((TwoSAT.pickPivotDataC f a).2+1)^2+1) := by
        simp only [solverBudget15]
        change eliminationBudget15 p n f.length+canonicalFactor15 p n*(c.2+1)+solverBudget15 p n c.1+
          (match child.1 with | none => 0 | some a => pivotFactor p n*(TwoSAT.pickPivotDataC f a).2)+
          5*p.length+100+2*scalarCeiling (n+1)≤_
        rw [hh]
        dsimp only
        nlinarith only [he1,hc1,hr1,hp1,hd]
      have hbig := hb.trans (Nat.mul_le_mul_left K hsum)
      have hh' : (TwoSAT.solveFirstOrderC n (TwoSAT.canonicalC (TwoSAT.eliminateC f).1).1).1=some a := hh
      simpa only [TwoSAT.solveFirstOrderC,hh',e,c,child,Nat.add_assoc] using hbig

theorem solve_source_execution15 (p : Program) (code : SolverCode15 p) (n : Nat) (f : TwoSAT.Formula n) :
    ∃ t, Eval p [formulaVal f,.nat n] solveBody15 (assignmentOptionVal15 (TwoSAT.solveFirstOrderC n f).1) t ∧
      t≤100000000*(p.length+1)*(n+10)^8*((TwoSAT.solveFirstOrderC n f).2+1)^2 := by
  obtain ⟨t,ht,hb⟩ := solve_body_execution15 p code n f
  exact ⟨t,ht,hb.trans ((solverBudget_source_bound15 p n n f (by rfl)).trans
    (Nat.mul_le_mul_right _ (solverCoefficient_polynomial15 p n)))⟩

def solverProgram15 : Program :=
  [(100,appendBody),(101,rangeBody)]++pivotProgram++[
    (160,basesBody15),(161,negativesBody15),(162,crossRowBody15),(163,crossBody15),
    (164,eliminateBody15),(165,literalsBody15),(166,atomUniverseBody15),(167,atomEqBody15),
    (168,clauseEqBody15),(169,clauseMemBody15),(170,filterMemBody15),(171,canonicalBody15),(172,solveBody15)]

theorem solver_program_code15 : SolverCode15 solverProgram15 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem closed_solver_execution15 (n : Nat) (f : TwoSAT.Formula n) :
    ∃ t, Eval solverProgram15 [formulaVal f,.nat n] solveBody15
      (assignmentOptionVal15 (TwoSAT.solveFirstOrderC n f).1) t ∧
      t≤100000000*(solverProgram15.length+1)*(n+10)^8*((TwoSAT.solveFirstOrderC n f).2+1)^2 :=
  solve_source_execution15 solverProgram15 solver_program_code15 n f

end SmallDiameterColoring.SIM14.SAT
