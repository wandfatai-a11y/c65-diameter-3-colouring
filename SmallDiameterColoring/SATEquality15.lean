import SmallDiameterColoring.SATElimination15

namespace SmallDiameterColoring.SIM14.SAT

open Arithmetic

def atomEqBody15 : Expr :=
  .ite (.bin .eq (.fst (.var 0)) (.fst (.var 1)))
    (.ite (.bin .eq (.fst (.var 0)) (.lit 0))
      (.bin .eq (.snd (.var 0)) (.snd (.var 1)))
      (.ite (.bin .eq (.fst (.snd (.var 0))) (.fst (.snd (.var 1))))
        (.bin .eq (.snd (.snd (.var 0))) (.snd (.snd (.var 1)))) (.lit 0))) (.lit 0)

def equalityBudget15 (n : Nat) : Nat := 100+4*scalarCeiling (n+2)

theorem equality_scalar15 (n a b : Nat) (ha : a≤n+4) (hb : b≤n+4) :
    scalarCost .eq a b≤scalarCeiling (n+2) := by
  apply scalarCost_bound .eq _ _ (n+2+2) <;> try omega
  simp only [evalOp]
  split <;> omega

theorem bitNat_bound15 (b : Bool) : bitNat b≤1 := by cases b <;> decide

theorem atomEq_body_execution15 (p : Program) {n : Nat} (a b : TwoSAT.Atom n) :
    ∃ t, Eval p [atomVal a,atomVal b] atomEqBody15 (boolVal (decide (a=b))) t ∧
      t≤equalityBudget15 n := by
  cases a with
  | constant ba =>
    cases b with
    | constant bb =>
      let env := [atomVal (TwoSAT.Atom.constant ba : TwoSAT.Atom n),atomVal (TwoSAT.Atom.constant bb : TwoSAT.Atom n)]
      have htags : Eval p env (.bin .eq (.fst (.var 0)) (.fst (.var 1))) (.nat 1)
          (5+scalarCost .eq 0 0) := by
        simpa only [env,evalOp,if_pos rfl] using Eval.bin .eq
          (Eval.fst (Eval.var (p := p) (rfl : env[0]?=some (atomVal (n := n) (.constant ba)))))
          (Eval.fst (Eval.var (p := p) (rfl : env[1]?=some (atomVal (n := n) (.constant bb)))))
      have hzero : Eval p env (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat 1)
          (3+scalarCost .eq 0 0) := by
        simpa only [evalOp,if_pos rfl,Nat.size_zero] using Eval.bin .eq
          (Eval.fst (Eval.var (p := p) (rfl : env[0]?=some (atomVal (n := n) (.constant ba))))) (Eval.lit env 0)
      have heq : Eval p env (.bin .eq (.snd (.var 0)) (.snd (.var 1)))
          (.nat (evalOp .eq (bitNat ba) (bitNat bb))) (5+scalarCost .eq (bitNat ba) (bitNat bb)) :=
        Eval.bin .eq (Eval.snd (Eval.var rfl)) (Eval.snd (Eval.var rfl))
      have hv : Value.nat (evalOp .eq (bitNat ba) (bitNat bb))=
          boolVal (decide ((TwoSAT.Atom.constant ba : TwoSAT.Atom n)=.constant bb)) := by
        cases ba <;> cases bb <;> rfl
      rw [hv] at heq
      have h := Eval.ite_pos (no := .lit 0) (by decide : (1:Nat)≠0) htags
        (Eval.ite_pos (no := .ite (.bin .eq (.fst (.snd (.var 0))) (.fst (.snd (.var 1))))
          (.bin .eq (.snd (.snd (.var 0))) (.snd (.snd (.var 1)))) (.lit 0))
          (by decide : (1:Nat)≠0) hzero heq)
      refine ⟨_,h,?_⟩
      have h0 := equality_scalar15 n 0 0 (by omega) (by omega)
      have h1 := equality_scalar15 n (bitNat ba) (bitNat bb)
        ((bitNat_bound15 ba).trans (by omega)) ((bitNat_bound15 bb).trans (by omega))
      simp only [Nat.size_one]
      unfold equalityBudget15
      omega
    | literal v bb =>
      let env := [atomVal (TwoSAT.Atom.constant ba : TwoSAT.Atom n),atomVal (.literal v bb)]
      have hc : Eval p env (.bin .eq (.fst (.var 0)) (.fst (.var 1))) (.nat 0)
          (5+scalarCost .eq 0 1) := by
        simpa only [evalOp,if_neg (by decide : ¬(0:Nat)=1)] using Eval.bin .eq
          (Eval.fst (Eval.var (p := p) (rfl : env[0]?=some (atomVal (n := n) (.constant ba)))))
          (Eval.fst (Eval.var (p := p) (rfl : env[1]?=some (atomVal (.literal v bb)))))
      have h := Eval.ite_zero (yes := .ite (.bin .eq (.fst (.var 0)) (.lit 0))
        (.bin .eq (.snd (.var 0)) (.snd (.var 1)))
        (.ite (.bin .eq (.fst (.snd (.var 0))) (.fst (.snd (.var 1))))
          (.bin .eq (.snd (.snd (.var 0))) (.snd (.snd (.var 1)))) (.lit 0))) hc (Eval.lit env 0)
      refine ⟨7+scalarCost .eq 0 1,?_,?_⟩
      · convert h using 1 <;> simp [env,atomEqBody15,boolVal,Nat.size_zero] <;> ring
      · have hh := equality_scalar15 n 0 1 (by omega) (by omega)
        unfold equalityBudget15
        omega
  | literal v ba =>
    cases b with
    | constant bb =>
      let env := [atomVal (TwoSAT.Atom.literal v ba),atomVal (n := n) (.constant bb)]
      have hc : Eval p env (.bin .eq (.fst (.var 0)) (.fst (.var 1))) (.nat 0)
          (5+scalarCost .eq 1 0) := by
        simpa only [evalOp,if_neg (by decide : ¬(1:Nat)=0),Nat.size_zero] using Eval.bin .eq
          (Eval.fst (Eval.var (p := p) (rfl : env[0]?=some (atomVal (.literal v ba)))))
          (Eval.fst (Eval.var (p := p) (rfl : env[1]?=some (atomVal (n := n) (.constant bb)))))
      have h := Eval.ite_zero (yes := .ite (.bin .eq (.fst (.var 0)) (.lit 0))
        (.bin .eq (.snd (.var 0)) (.snd (.var 1)))
        (.ite (.bin .eq (.fst (.snd (.var 0))) (.fst (.snd (.var 1))))
          (.bin .eq (.snd (.snd (.var 0))) (.snd (.snd (.var 1)))) (.lit 0))) hc (Eval.lit env 0)
      refine ⟨7+scalarCost .eq 1 0,?_,?_⟩
      · convert h using 1 <;> simp [env,atomEqBody15,boolVal,Nat.size_zero] <;> ring
      · have hh := equality_scalar15 n 1 0 (by omega) (by omega)
        unfold equalityBudget15
        omega
    | literal w bb =>
      let env := [atomVal (TwoSAT.Atom.literal v ba),atomVal (.literal w bb)]
      have htags : Eval p env (.bin .eq (.fst (.var 0)) (.fst (.var 1))) (.nat 1)
          (5+scalarCost .eq 1 1) := by
        simpa only [evalOp,if_pos rfl] using Eval.bin .eq
          (Eval.fst (Eval.var (p := p) (rfl : env[0]?=some (atomVal (.literal v ba)))))
          (Eval.fst (Eval.var (p := p) (rfl : env[1]?=some (atomVal (.literal w bb)))))
      have hzero : Eval p env (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat 0)
          (3+scalarCost .eq 1 0) := by
        simpa only [evalOp,if_neg (by decide : ¬(1:Nat)=0),Nat.size_zero] using Eval.bin .eq
          (Eval.fst (Eval.var (p := p) (rfl : env[0]?=some (atomVal (.literal v ba))))) (Eval.lit env 0)
      have hindices : Eval p env (.bin .eq (.fst (.snd (.var 0))) (.fst (.snd (.var 1))))
          (.nat (evalOp .eq v.val w.val)) (7+scalarCost .eq v.val w.val) :=
        Eval.bin .eq (Eval.fst (Eval.snd (Eval.var rfl))) (Eval.fst (Eval.snd (Eval.var rfl)))
      have h0 := equality_scalar15 n 1 1 (by omega) (by omega)
      have h1 := equality_scalar15 n 1 0 (by omega) (by omega)
      have h2 := equality_scalar15 n v.val w.val (by have := v.isLt; omega) (by have := w.isLt; omega)
      by_cases hv : v=w
      · subst w
        have hi : Eval p env (.bin .eq (.fst (.snd (.var 0))) (.fst (.snd (.var 1))))
            (.nat 1) (7+scalarCost .eq v.val v.val) := by simpa only [evalOp,if_pos rfl] using hindices
        have heq : Eval p env (.bin .eq (.snd (.snd (.var 0))) (.snd (.snd (.var 1))))
            (.nat (evalOp .eq (bitNat ba) (bitNat bb))) (7+scalarCost .eq (bitNat ba) (bitNat bb)) :=
          Eval.bin .eq (Eval.snd (Eval.snd (Eval.var rfl))) (Eval.snd (Eval.snd (Eval.var rfl)))
        have heqv : Value.nat (evalOp .eq (bitNat ba) (bitNat bb))=
            boolVal (decide ((TwoSAT.Atom.literal v ba)=.literal v bb)) := by cases ba <;> cases bb <;> simp [evalOp,bitNat,boolVal]
        rw [heqv] at heq
        have h := Eval.ite_pos (no := .lit 0) (by decide : (1:Nat)≠0) htags
          (Eval.ite_zero (yes := .bin .eq (.snd (.var 0)) (.snd (.var 1))) hzero
            (Eval.ite_pos (no := .lit 0) (by decide : (1:Nat)≠0) hi heq))
        refine ⟨_,h,?_⟩
        have h3 := equality_scalar15 n (bitNat ba) (bitNat bb)
          ((bitNat_bound15 ba).trans (by omega)) ((bitNat_bound15 bb).trans (by omega))
        simp only [Nat.size_one]
        unfold equalityBudget15
        omega
      · have hval : v.val≠w.val := by intro he; exact hv (Fin.ext he)
        have hi : Eval p env (.bin .eq (.fst (.snd (.var 0))) (.fst (.snd (.var 1))))
            (.nat 0) (7+scalarCost .eq v.val w.val) := by simpa only [evalOp,if_neg hval] using hindices
        have h := Eval.ite_pos (no := .lit 0) (by decide : (1:Nat)≠0) htags
          (Eval.ite_zero (yes := .bin .eq (.snd (.var 0)) (.snd (.var 1))) hzero
            (Eval.ite_zero (yes := .bin .eq (.snd (.snd (.var 0))) (.snd (.snd (.var 1)))) hi (Eval.lit env 0)))
        refine ⟨20+scalarCost .eq 1 1+scalarCost .eq 1 0+scalarCost .eq v.val w.val,?_,?_⟩
        · convert h using 1 <;> simp [env,atomEqBody15,boolVal,hv,Nat.size_zero] <;> ring
        · try simp only [Nat.size_one]
          unfold equalityBudget15
          omega

def clauseEqBody15 : Expr :=
  .letE (.call 167 [.fst (.var 0),.fst (.var 1)])
    (.letE (.call 167 [.snd (.var 1),.snd (.var 2)]) (.bin .mul (.var 1) (.var 0)))

def clauseEqualityBudget15 (p : Program) (n : Nat) : Nat :=
  2*equalityBudget15 n+2*p.length+40+scalarCeiling 2

theorem clauseEq_body_execution15 (p : Program) (he : lookup p 167=some atomEqBody15)
    {n : Nat} (a b : TwoSAT.Clause n) :
    ∃ t, Eval p [clauseVal a,clauseVal b] clauseEqBody15 (boolVal (decide (a=b))) t ∧
      t≤clauseEqualityBudget15 p n := by
  obtain ⟨ta,hta,hba⟩ := atomEq_body_execution15 p a.1 b.1
  obtain ⟨tb,htb,hbb⟩ := atomEq_body_execution15 p a.2 b.2
  let x := decide (a.1=b.1)
  let y := decide (a.2=b.2)
  have haa : Evals p [clauseVal a,clauseVal b] [.fst (.var 0),.fst (.var 1)]
      [atomVal a.1,atomVal b.1] 8 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
  have hac := Eval.call haa he hta
  have hba' : Evals p [boolVal x,clauseVal a,clauseVal b] [.snd (.var 1),.snd (.var 2)]
      [atomVal a.2,atomVal b.2] 10 :=
    Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
  have hbc := Eval.call hba' he htb
  have hmul : Eval p [boolVal y,boolVal x,clauseVal a,clauseVal b] (.bin .mul (.var 1) (.var 0))
      (.nat (evalOp .mul (bitNat x) (bitNat y))) (3+scalarCost .mul (bitNat x) (bitNat y)) :=
    Eval.bin .mul (Eval.var rfl) (Eval.var rfl)
  have hv : Value.nat (evalOp .mul (bitNat x) (bitNat y))=boolVal (decide (a=b)) := by
    have hxy : decide (a=b)=(x && y) := by simp [x,y,Prod.ext_iff]
    rw [hxy]
    cases x <;> cases y <;> rfl
  rw [hv] at hmul
  have h := Eval.letE hac (Eval.letE hbc hmul)
  refine ⟨_,h,?_⟩
  have hs : scalarCost .mul (bitNat x) (bitNat y)≤scalarCeiling 2 := by
    cases x <;> cases y <;> norm_num [scalarCost,evalOp,scalarCeiling,bitNat]
  unfold clauseEqualityBudget15
  omega

def clauseMemBody15 : Expr :=
  .ite (.isnil (.var 1)) (.lit 0)
    (.letE (.call 168 [.var 0,.fst (.var 1)])
      (.ite (.var 0) (.lit 1) (.call 169 [.var 1,.snd (.var 2)])))

def clauseMemBudget15 (p : Program) (n m : Nat) : Nat :=
  (m+1)*(clauseEqualityBudget15 p n+2*p.length+40)

theorem clauseMem_source_execution15 (p : Program)
    (ha : lookup p 167=some atomEqBody15) (hc : lookup p 168=some clauseEqBody15)
    (hm : lookup p 169=some clauseMemBody15) {n : Nat} (a : TwoSAT.Clause n) (f : TwoSAT.Formula n) :
    ∃ t, Eval p [clauseVal a,formulaVal f] clauseMemBody15 (boolVal (decide (a∈f))) t ∧
      t≤(clauseEqualityBudget15 p n+2*p.length+40)*(Exec.memC a f).2 := by
  induction f with
  | nil =>
    have hc : Eval p [clauseVal a,formulaVal (n := n) []] (.isnil (.var 1)) (.nat 1) 3 := Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call 168 [.var 0,.fst (.var 1)])
      (.ite (.var 0) (.lit 1) (.call 169 [.var 1,.snd (.var 2)])))
      (by decide : (1:Nat)≠0) hc (Eval.lit _ 0)
    refine ⟨6,?_,?_⟩
    · simpa [clauseMemBody15,boolVal] using h
    · simp only [Exec.memC,Nat.mul_one,Nat.size_one,Nat.size_zero]
      omega
  | cons cl f ih =>
    obtain ⟨te,hte,hbe⟩ := clauseEq_body_execution15 p ha a cl
    have hea : Evals p [clauseVal a,formulaVal (cl::f)] [.var 0,.fst (.var 1)] [clauseVal a,clauseVal cl] 7 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
    have hec := Eval.call hea hc hte
    have hz : Eval p [clauseVal a,formulaVal (cl::f)] (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    by_cases hEq : a=cl
    · have htest : Eval p [boolVal (decide (a=cl)),clauseVal a,formulaVal (cl::f)] (.var 0) (.nat 1) 1 := by
        simpa [boolVal,hEq] using Eval.var (p := p) (rfl :
          ([boolVal (decide (a=cl)),clauseVal a,formulaVal (cl::f)] : List Value)[0]?=some (boolVal (decide (a=cl))))
      have h := Eval.ite_zero (yes := .lit 0) hz (Eval.letE hec
        (Eval.ite_pos (no := .call 169 [.var 1,.snd (.var 2)]) (by decide : (1:Nat)≠0) htest (Eval.lit _ 1)))
      refine ⟨te+p.length+18,?_,?_⟩
      · convert h using 1 <;> simp [clauseMemBody15,boolVal,hEq] <;> ring
      · simp only [Exec.memC,if_pos hEq,Nat.mul_one,Nat.size_one]
        nlinarith
    · obtain ⟨tr,htr,hbr⟩ := ih
      have hra : Evals p [boolVal (decide (a=cl)),clauseVal a,formulaVal (cl::f)] [.var 1,.snd (.var 2)]
          [clauseVal a,formulaVal f] 9 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
      have hrc := Eval.call hra hm htr
      have htest : Eval p [boolVal (decide (a=cl)),clauseVal a,formulaVal (cl::f)] (.var 0) (.nat 0) 1 := by
        simpa [boolVal,hEq] using Eval.var (p := p) (rfl :
          ([boolVal (decide (a=cl)),clauseVal a,formulaVal (cl::f)] : List Value)[0]?=some (boolVal (decide (a=cl))))
      have h := Eval.ite_zero (yes := .lit 0) hz (Eval.letE hec (Eval.ite_zero (yes := .lit 1) htest hrc))
      refine ⟨te+tr+2*p.length+25,?_,?_⟩
      · convert h using 1 <;> simp [clauseMemBody15,boolVal,hEq] <;> ring
      · simp only [Exec.memC,if_neg hEq] at *
        nlinarith

theorem clauseMem_body_execution15 (p : Program)
    (ha : lookup p 167=some atomEqBody15) (hc : lookup p 168=some clauseEqBody15)
    (hm : lookup p 169=some clauseMemBody15) {n : Nat} (a : TwoSAT.Clause n) (f : TwoSAT.Formula n) :
    ∃ t, Eval p [clauseVal a,formulaVal f] clauseMemBody15 (boolVal (decide (a∈f))) t ∧
      t≤clauseMemBudget15 p n f.length := by
  obtain ⟨t,ht,hb⟩ := clauseMem_source_execution15 p ha hc hm a f
  refine ⟨t,ht,?_⟩
  exact hb.trans (by unfold clauseMemBudget15; nlinarith [Exec.memC_bound a f])

end SmallDiameterColoring.SIM14.SAT
