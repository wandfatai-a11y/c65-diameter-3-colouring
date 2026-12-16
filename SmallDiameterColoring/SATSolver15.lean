import SmallDiameterColoring.SATCanonical15

namespace SmallDiameterColoring.SIM14.SAT

open Arithmetic

def assignmentOptionVal15 {n : Nat} : Option (TwoSAT.AssignmentData n) → Value
  | none => .nil
  | some a => .pair (assignmentVal a) .nil

def solveFinish15 : Expr := .pair (.pair (.var 0) (.fst (.var 1))) .nil

def solveChild15 : Expr :=
  .ite (.isnil (.var 0)) .nil (.letE (.call 158 [.fst (.var 0),.var 4]) solveFinish15)

def solveStep15 : Expr :=
  .letE (.call 164 [.var 0])
    (.letE (.bin .sub (.var 2) (.lit 1))
      (.letE (.call 171 [.var 1,.var 0])
        (.letE (.call 172 [.var 0,.var 1]) solveChild15)))

def solveBase15 : Expr := .letE (.call 153 [.nil,.var 0]) (.ite (.var 0) (.pair .nil .nil) .nil)

def solveBody15 : Expr := .ite (.bin .eq (.var 1) (.lit 0)) solveBase15 solveStep15

structure SolverCode15 (p : Program) : Prop where
  append : lookup p 100=some appendBody
  range : lookup p 101=some rangeBody
  query : lookup p 150=some queryBody
  atom : lookup p 151=some evalBody
  clause : lookup p 152=some clauseBody
  satisfies : lookup p 153=some satisfiesBody
  atoms : lookup p 154=some atomsBody
  lower : lookup p 155=some lowerBody
  split : lookup p 156=some splitBody
  positives : lookup p 157=some positivesBody
  pivot : lookup p 158=some pivotBody
  bases : lookup p 160=some basesBody15
  negatives : lookup p 161=some negativesBody15
  row : lookup p 162=some crossRowBody15
  cross : lookup p 163=some crossBody15
  eliminate : lookup p 164=some eliminateBody15
  literals : lookup p 165=some literalsBody15
  atomUniverse : lookup p 166=some atomUniverseBody15
  atomEq : lookup p 167=some atomEqBody15
  clauseEq : lookup p 168=some clauseEqBody15
  mem : lookup p 169=some clauseMemBody15
  filter : lookup p 170=some filterMemBody15
  canonical : lookup p 171=some canonicalBody15
  solve : lookup p 172=some solveBody15

def solverBudget15 (p : Program) : (n : Nat) → TwoSAT.Formula n → Nat
  | 0,f => satisfiesTime p TwoSAT.AssignmentData.nil f+p.length+30+scalarCeiling 0
  | n+1,f =>
    let e := (TwoSAT.eliminateC f).1
    let c := TwoSAT.canonicalC e
    let child := TwoSAT.solveFirstOrderC n c.1
    eliminationBudget15 p n f.length+canonicalFactor15 p n*(c.2+1)+solverBudget15 p n c.1+
      (match child.1 with | none => 0 | some a => pivotFactor p n*(TwoSAT.pickPivotDataC f a).2)+
      5*p.length+100+2*scalarCeiling (n+1)

theorem solve_body_execution15 (p : Program) (code : SolverCode15 p)
    (n : Nat) (f : TwoSAT.Formula n) :
    ∃ t, Eval p [formulaVal f,.nat n] solveBody15 (assignmentOptionVal15 (TwoSAT.solveFirstOrderC n f).1) t ∧
      t≤solverBudget15 p n f := by
  induction n with
  | zero =>
    have hs := satisfies_body_execution p code.query code.atom code.clause code.satisfies TwoSAT.AssignmentData.nil f
    have hsa : Evals p [formulaVal f,.nat 0] [.nil,.var 0] [assignmentVal TwoSAT.AssignmentData.nil,formulaVal f] 5 :=
      Evals.cons (Eval.nil _) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hsc := Eval.call hsa code.satisfies hs
    have hc : Eval p [formulaVal f,.nat 0] (.bin .eq (.var 1) (.lit 0)) (.nat 1)
        (3+scalarCost .eq 0 0) := by
      simpa [evalOp] using Eval.bin .eq
        (Eval.var (p := p) (rfl : ([formulaVal f,Value.nat 0] : List Value)[1]?=some (.nat 0)))
        (Eval.lit [formulaVal f,.nat 0] 0)
    cases htest : (TwoSAT.satisfiesDataC TwoSAT.AssignmentData.nil f).1 with
    | false =>
      rw [htest] at hsc
      have ht : Eval p [boolVal false,formulaVal f,.nat 0] (.var 0) (.nat 0) 1 := Eval.var rfl
      have hf := Eval.ite_zero (yes := .pair .nil .nil) ht (Eval.nil _)
      have h := Eval.ite_pos (no := solveStep15) (by decide : (1:Nat)≠0) hc (Eval.letE hsc hf)
      refine ⟨satisfiesTime p TwoSAT.AssignmentData.nil f+p.length+15+scalarCost .eq 0 0,?_,?_⟩
      · convert h using 1 <;> simp [solveBody15,solveBase15,TwoSAT.solveFirstOrderC,htest,assignmentOptionVal15] <;> ring
      · unfold solverBudget15
        norm_num [scalarCost,evalOp,scalarCeiling]
    | true =>
      rw [htest] at hsc
      have ht : Eval p [boolVal true,formulaVal f,.nat 0] (.var 0) (.nat 1) 1 := Eval.var rfl
      have hf := Eval.ite_pos (no := .nil) (by decide : (1:Nat)≠0) ht (Eval.pair (Eval.nil _) (Eval.nil _))
      have h := Eval.ite_pos (no := solveStep15) (by decide : (1:Nat)≠0) hc (Eval.letE hsc hf)
      refine ⟨satisfiesTime p TwoSAT.AssignmentData.nil f+p.length+18+scalarCost .eq 0 0,?_,?_⟩
      · convert h using 1 <;> simp [solveBody15,solveBase15,TwoSAT.solveFirstOrderC,htest,assignmentOptionVal15,assignmentVal,TwoSAT.AssignmentData.cells,listVal] <;> ring
      · unfold solverBudget15
        norm_num [scalarCost,evalOp,scalarCeiling]
  | succ n ih =>
    let e := (TwoSAT.eliminateC f).1
    let c := (TwoSAT.canonicalC e).1
    obtain ⟨te,hte,hbe⟩ := eliminate_body_execution15 p code.lower code.split code.bases code.positives
      code.negatives code.row code.cross code.append f
    obtain ⟨tc,htc,hbc⟩ := canonical_source_execution15 p code.append code.range code.literals code.atomUniverse
      code.atomEq code.clauseEq code.mem code.filter code.row code.cross n e
    obtain ⟨tr,htr,hbr⟩ := ih c
    have hea : Evals p [formulaVal f,.nat (n+1)] [.var 0] [formulaVal f] 3 :=
      Evals.cons (Eval.var rfl) (Evals.nil _)
    have hec := Eval.call hea code.eliminate hte
    have hsub : Eval p [formulaVal e,formulaVal f,.nat (n+1)] (.bin .sub (.var 2) (.lit 1))
        (.nat n) (5+scalarCost .sub (n+1) 1) := by
      simpa [evalOp] using Eval.bin .sub
        (Eval.var (p := p) (rfl : ([formulaVal e,formulaVal f,Value.nat (n+1)] : List Value)[2]?=some (.nat (n+1))))
        (Eval.lit [formulaVal e,formulaVal f,.nat (n+1)] 1)
    have hca : Evals p [.nat n,formulaVal e,formulaVal f,.nat (n+1)] [.var 1,.var 0]
        [formulaVal e,.nat n] 6 := Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hcc := Eval.call hca code.canonical htc
    have hra : Evals p [formulaVal c,.nat n,formulaVal e,formulaVal f,.nat (n+1)] [.var 0,.var 1]
        [formulaVal c,.nat n] 6 := Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hrc := Eval.call hra code.solve htr
    have hcond : Eval p [formulaVal f,.nat (n+1)] (.bin .eq (.var 1) (.lit 0)) (.nat 0)
        (3+scalarCost .eq (n+1) 0) := by
      simpa [evalOp] using Eval.bin .eq
        (Eval.var (p := p) (rfl : ([formulaVal f,Value.nat (n+1)] : List Value)[1]?=some (.nat (n+1))))
        (Eval.lit [formulaVal f,.nat (n+1)] 0)
    have hEq : scalarCost .eq (n+1) 0≤scalarCeiling (n+1) := by
      apply scalarCost_bound .eq _ _ (n+1+2) <;> simp [evalOp] <;> omega
    have hSub : scalarCost .sub (n+1) 1≤scalarCeiling (n+1) := by
      apply scalarCost_bound .sub _ _ (n+1+2) <;> simp [evalOp] <;> omega
    cases hchild : (TwoSAT.solveFirstOrderC n c).1 with
    | none =>
      rw [hchild] at hrc
      have hnil : Eval p [.nil,formulaVal c,.nat n,formulaVal e,formulaVal f,.nat (n+1)] (.isnil (.var 0)) (.nat 1) 2 :=
        Eval.isnil_nil (Eval.var rfl)
      have hfinish := Eval.ite_pos (no := .letE (.call 158 [.fst (.var 0),.var 4]) solveFinish15)
        (by decide : (1:Nat)≠0) hnil (Eval.nil _)
      have h := Eval.ite_zero (yes := solveBase15) hcond
        (Eval.letE hec (Eval.letE hsub (Eval.letE hcc (Eval.letE hrc hfinish))))
      refine ⟨te+tc+tr+3*p.length+36+scalarCost .eq (n+1) 0+scalarCost .sub (n+1) 1,?_,?_⟩
      · convert h using 1 <;> simp [solveBody15,solveStep15,solveChild15,TwoSAT.solveFirstOrderC,e,c,hchild,assignmentOptionVal15] <;> ring
      · simp only [solverBudget15]
        change te+tc+tr+3*p.length+36+scalarCost .eq (n+1) 0+scalarCost .sub (n+1) 1≤
          eliminationBudget15 p n f.length+canonicalFactor15 p n*((TwoSAT.canonicalC e).2+1)+
          solverBudget15 p n c+(match (TwoSAT.solveFirstOrderC n c).1 with | none => 0 | some a => pivotFactor p n*(TwoSAT.pickPivotDataC f a).2)+
          5*p.length+100+2*scalarCeiling (n+1)
        rw [hchild]
        dsimp only
        nlinarith
    | some a =>
      rw [hchild] at hrc
      obtain ⟨tp,htp,hbp⟩ := pivot_body_execution p code.query code.atom code.atoms code.lower code.split code.positives f a
      let answer := assignmentOptionVal15 (some a)
      let env := [answer,formulaVal c,Value.nat n,formulaVal e,formulaVal f,Value.nat (n+1)]
      have hpa : Evals p env [.fst (.var 0),.var 4] [assignmentVal a,formulaVal f] 10 :=
        Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
      have hpc := Eval.call hpa code.pivot htp
      let b := (TwoSAT.pickPivotDataC f a).1
      let postEnv := [boolVal b,answer,formulaVal c,Value.nat n,formulaVal e,formulaVal f,Value.nat (n+1)]
      have hpivot : Eval p postEnv (.var 0) (boolVal b) 1 := Eval.var rfl
      have htail : Eval p postEnv (.fst (.var 1)) (assignmentVal a) 3 := Eval.fst (Eval.var rfl)
      have hanswer : Eval p postEnv solveFinish15 (assignmentOptionVal15 (some (TwoSAT.AssignmentData.cons b a))) 7 := by
        simpa [solveFinish15,assignmentOptionVal15,assignmentVal,TwoSAT.AssignmentData.cells,listVal] using
          Eval.pair (Eval.pair hpivot htail) (Eval.nil postEnv)
      have hnil : Eval p env (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
      have hfinish := Eval.ite_zero (yes := .nil) hnil (Eval.letE hpc hanswer)
      have h := Eval.ite_zero (yes := solveBase15) hcond
        (Eval.letE hec (Eval.letE hsub (Eval.letE hcc (Eval.letE hrc hfinish))))
      refine ⟨te+tc+tr+tp+4*p.length+53+scalarCost .eq (n+1) 0+scalarCost .sub (n+1) 1,?_,?_⟩
      · convert h using 1 <;> (try simp [solveBody15,solveStep15,solveChild15,TwoSAT.solveFirstOrderC,e,c,hchild,assignmentOptionVal15,b,answer,env]) <;> ring
      · simp only [solverBudget15]
        change te+tc+tr+tp+4*p.length+53+scalarCost .eq (n+1) 0+scalarCost .sub (n+1) 1≤
          eliminationBudget15 p n f.length+canonicalFactor15 p n*((TwoSAT.canonicalC e).2+1)+
          solverBudget15 p n c+(match (TwoSAT.solveFirstOrderC n c).1 with | none => 0 | some a => pivotFactor p n*(TwoSAT.pickPivotDataC f a).2)+
          5*p.length+100+2*scalarCeiling (n+1)
        rw [hchild]
        dsimp only
        nlinarith

end SmallDiameterColoring.SIM14.SAT
