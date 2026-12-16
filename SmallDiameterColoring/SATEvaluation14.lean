import SmallDiameterColoring.ArithmeticPrograms14
import SmallDiameterColoring.SATDataEval13

namespace SmallDiameterColoring.SIM14.SAT

open Arithmetic

def assignmentVal {n : Nat} (a : TwoSAT.AssignmentData n) : Value :=
  listVal (a.cells.map boolVal)

def atomVal {n : Nat} : TwoSAT.Atom n → Value
  | .constant b => .pair (.nat 0) (boolVal b)
  | .literal v b => .pair (.nat 1) (.pair (.nat v.val) (boolVal b))

def clauseVal {n : Nat} (cl : TwoSAT.Clause n) : Value := .pair (atomVal cl.1) (atomVal cl.2)
def formulaVal {n : Nat} (f : TwoSAT.Formula n) : Value := listVal (f.map clauseVal)

def queryBody : Expr :=
  .ite (.bin .eq (.var 1) (.lit 0)) (.fst (.var 0))
    (.call 150 [.snd (.var 0),.bin .sub (.var 1) (.lit 1)])

def queryTime (p : Program) : Nat → Nat
  | 0 => 7+scalarCost .eq 0 0
  | k+1 => queryTime p k+p.length+14+scalarCost .sub (k+1) 1+scalarCost .eq (k+1) 0

theorem query_body_execution (p : Program) (hp : lookup p 150=some queryBody)
    {n : Nat} (a : TwoSAT.AssignmentData n) (v : Fin n) :
    Eval p [assignmentVal a,.nat v.val] queryBody (boolVal (a.queryDataC v).1) (queryTime p v.val) := by
  induction a with
  | nil => exact Fin.elim0 v
  | cons b a ih =>
    refine Fin.cases ?_ (fun u => ?_) v
    · have hc : Eval p [assignmentVal (.cons b a),.nat 0]
          (.bin .eq (.var 1) (.lit 0)) (.nat 1) (3+scalarCost .eq 0 0) := by
        simpa [evalOp] using Eval.bin BinOp.eq
          (Eval.var (p := p) (rfl : ([assignmentVal (.cons b a),Value.nat 0] : List Value)[1]?=some (.nat 0)))
          (Eval.lit [assignmentVal (.cons b a),.nat 0] 0)
      have hh : Eval p [assignmentVal (.cons b a),.nat 0] (.fst (.var 0)) (boolVal b) 2 :=
        Eval.fst (Eval.var rfl)
      have h := Eval.ite_pos (no := .call 150 [.snd (.var 0),.bin .sub (.var 1) (.lit 1)])
        (by decide : (1 : Nat)≠0) hc hh
      convert h using 1 <;> simp [queryBody,queryTime,TwoSAT.AssignmentData.queryDataC,Nat.size_one] <;> omega
    · have hc : Eval p [assignmentVal (.cons b a),.nat (u.val+1)]
          (.bin .eq (.var 1) (.lit 0)) (.nat 0) (3+scalarCost .eq (u.val+1) 0) := by
        simpa [evalOp] using Eval.bin BinOp.eq
          (Eval.var (p := p) (rfl : ([assignmentVal (.cons b a),Value.nat (u.val+1)] : List Value)[1]?=some (.nat (u.val+1))))
          (Eval.lit [assignmentVal (.cons b a),.nat (u.val+1)] 0)
      have hs : Eval p [assignmentVal (.cons b a),.nat (u.val+1)]
          (.bin .sub (.var 1) (.lit 1)) (.nat u.val) (4+scalarCost .sub (u.val+1) 1) := by
        simpa [evalOp] using Eval.bin BinOp.sub
          (Eval.var (p := p) (rfl : ([assignmentVal (.cons b a),Value.nat (u.val+1)] : List Value)[1]?=some (.nat (u.val+1))))
          (Eval.lit [assignmentVal (.cons b a),.nat (u.val+1)] 1)
      have hargs : Evals p [assignmentVal (.cons b a),.nat (u.val+1)]
          [.snd (.var 0),.bin .sub (.var 1) (.lit 1)] [assignmentVal a,.nat u.val]
          (9+scalarCost .sub (u.val+1) 1) := by
        convert Evals.cons (Eval.snd (Eval.var (p := p) (rfl :
          ([assignmentVal (.cons b a),Value.nat (u.val+1)] : List Value)[0]?=some (assignmentVal (.cons b a)))))
          (Evals.cons hs (Evals.nil _)) using 1 <;> simp [assignmentVal,TwoSAT.AssignmentData.cells,listVal] <;> omega
      have hr := Eval.call hargs hp (ih u)
      have h := Eval.ite_zero (yes := .fst (.var 0)) hc hr
      convert h using 1 <;> simp [queryBody,queryTime,TwoSAT.AssignmentData.queryDataC] <;> ring

theorem queryTime_bound (p : Program) (k : Nat) :
    queryTime p k≤(k+1)*(p.length+20+2*scalarCeiling k) := by
  induction k with
  | zero => norm_num [queryTime,scalarCost,evalOp,scalarCeiling]
  | succ k ih =>
    have hm := scalarCeiling_mono k (k+1) (by omega)
    have hs : scalarCost .sub (k+1) 1≤scalarCeiling (k+1) := by
      apply scalarCost_bound .sub _ _ (k+1+2) <;> simp [evalOp] <;> omega
    have he : scalarCost .eq (k+1) 0≤scalarCeiling (k+1) := by
      apply scalarCost_bound .eq _ _ (k+1+2) <;> simp [evalOp] <;> omega
    have hb : queryTime p k≤(k+1)*(p.length+20+2*scalarCeiling (k+1)) := by
      apply ih.trans
      exact Nat.mul_le_mul_left _ (by omega)
    rw [queryTime]
    nlinarith

def queryFactor (p : Program) (n : Nat) : Nat := 2*p.length+30+2*scalarCeiling n

theorem query_source_execution (p : Program) (hp : lookup p 150=some queryBody)
    {n : Nat} (a : TwoSAT.AssignmentData n) (v : Fin n) :
    ∃ ticks, Eval p [assignmentVal a,.nat v.val] (.call 150 [.var 0,.var 1])
      (boolVal (a.queryDataC v).1) ticks ∧ ticks≤queryFactor p n*(a.query v).2 := by
  have hb := query_body_execution p hp a v
  have hargs : Evals p [assignmentVal a,.nat v.val] [.var 0,.var 1] [assignmentVal a,.nat v.val] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have h := Eval.call hargs hp hb
  refine ⟨_,h,?_⟩
  have ht := queryTime_bound p v.val
  have hm := scalarCeiling_mono v.val n (Nat.le_of_lt v.isLt)
  have hb' : queryTime p v.val≤(v.val+1)*(p.length+20+2*scalarCeiling n) :=
    ht.trans (Nat.mul_le_mul_left _ (by omega))
  rw [a.query_cost]
  unfold queryFactor
  nlinarith

def bitNat (b : Bool) : Nat := if b then 1 else 0

def evalLiteralBody : Expr :=
  .letE (.call 150 [.var 0,.fst (.snd (.var 1))])
    (.bin .eq (.var 0) (.snd (.snd (.var 2))))

def evalBody : Expr :=
  .ite (.bin .eq (.fst (.var 1)) (.lit 0)) (.snd (.var 1)) evalLiteralBody

def atomTime (p : Program) {n : Nat} (a : TwoSAT.AssignmentData n) : TwoSAT.Atom n → Nat
  | .constant _ => 9+scalarCost .eq 0 0
  | .literal v b => queryTime p v.val+p.length+21+
      scalarCost .eq (bitNat (a.queryDataC v).1) (bitNat b)+scalarCost .eq 1 0

theorem eval_body_execution (p : Program) (hq : lookup p 150=some queryBody)
    {n : Nat} (a : TwoSAT.AssignmentData n) (atom : TwoSAT.Atom n) :
    Eval p [assignmentVal a,atomVal atom] evalBody (boolVal (TwoSAT.evalDataC a atom).1) (atomTime p a atom) := by
  cases atom with
  | constant b =>
    have hc : Eval p [assignmentVal a,atomVal (n := n) (.constant b)]
        (.bin .eq (.fst (.var 1)) (.lit 0)) (.nat 1) (4+scalarCost .eq 0 0) := by
      simpa [evalOp] using Eval.bin BinOp.eq
        (Eval.fst (Eval.var (p := p) (rfl :
          ([assignmentVal a,atomVal (n := n) (.constant b)] : List Value)[1]?=some (atomVal (n := n) (.constant b)))))
        (Eval.lit _ 0)
    have hv : Eval p [assignmentVal a,atomVal (n := n) (.constant b)] (.snd (.var 1)) (boolVal b) 3 :=
      Eval.snd (Eval.var rfl)
    have h := Eval.ite_pos (no := evalLiteralBody) (by decide : (1 : Nat)≠0) hc hv
    convert h using 1 <;> simp [evalBody,atomTime,TwoSAT.evalDataC,Nat.size_one] <;> omega
  | literal v b =>
    let q := (a.queryDataC v).1
    have hqbody := query_body_execution p hq a v
    have hargs : Evals p [assignmentVal a,atomVal (.literal v b)]
        [.var 0,.fst (.snd (.var 1))] [assignmentVal a,.nat v.val] 8 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.nil _))
    have hquery := Eval.call hargs hq hqbody
    have hleft : Eval p [boolVal q,assignmentVal a,atomVal (.literal v b)] (.var 0) (.nat (bitNat q)) 1 :=
      Eval.var rfl
    have hright : Eval p [boolVal q,assignmentVal a,atomVal (.literal v b)]
        (.snd (.snd (.var 2))) (.nat (bitNat b)) 5 :=
      Eval.snd (Eval.snd (Eval.var rfl))
    have hcmp := Eval.bin BinOp.eq hleft hright
    have heq : Value.nat (evalOp .eq (bitNat q) (bitNat b))=boolVal (q==b) := by
      cases hq' : q <;> cases b <;> rfl
    rw [heq] at hcmp
    have hc : Eval p [assignmentVal a,atomVal (.literal v b)]
        (.bin .eq (.fst (.var 1)) (.lit 0)) (.nat 0) (4+scalarCost .eq 1 0) := by
      simpa [evalOp] using Eval.bin BinOp.eq
        (Eval.fst (Eval.var (p := p) (rfl :
          ([assignmentVal a,atomVal (.literal v b)] : List Value)[1]?=some (atomVal (.literal v b)))))
        (Eval.lit _ 0)
    have h := Eval.ite_zero (yes := .snd (.var 1)) hc (Eval.letE hquery hcmp)
    convert h using 1 <;> simp [evalBody,evalLiteralBody,atomTime,TwoSAT.evalDataC,q] <;> ring

private theorem bitNat_le_one (b : Bool) : bitNat b≤1 := by cases b <;> decide

private theorem bool_eq_cost_bound (n : Nat) (a b : Bool) :
    scalarCost .eq (bitNat a) (bitNat b)≤scalarCeiling n := by
  apply scalarCost_bound .eq _ _ (n+2)
  · exact (bitNat_le_one a).trans (by omega)
  · exact (bitNat_le_one b).trans (by omega)
  · change (if bitNat a=bitNat b then 1 else 0)≤n+2
    split <;> omega

def atomFactor (p : Program) (n : Nat) : Nat := 3*p.length+100+4*scalarCeiling n

theorem atomTime_source_bound (p : Program) {n : Nat} (a : TwoSAT.AssignmentData n)
    (atom : TwoSAT.Atom n) : atomTime p a atom≤atomFactor p n*(TwoSAT.evalDataC a atom).2 := by
  cases atom with
  | constant b =>
    simp only [atomTime,TwoSAT.evalDataC,Nat.mul_one]
    norm_num [scalarCost,evalOp]
    unfold atomFactor
    omega
  | literal v b =>
    have hq := queryTime_bound p v.val
    have hm := scalarCeiling_mono v.val n (Nat.le_of_lt v.isLt)
    have hq' : queryTime p v.val≤(v.val+1)*(p.length+20+2*scalarCeiling n) :=
      hq.trans (Nat.mul_le_mul_left _ (by omega))
    have hb := bool_eq_cost_bound n (a.queryDataC v).1 b
    have hc := bool_eq_cost_bound n true false
    change scalarCost .eq 1 0≤scalarCeiling n at hc
    simp only [TwoSAT.AssignmentData.queryDataC_exact] at hb
    simp only [atomTime,TwoSAT.evalDataC,TwoSAT.AssignmentData.queryDataC_exact,a.query_cost]
    unfold atomFactor
    nlinarith

def evalFactor (p : Program) (n : Nat) : Nat := atomFactor p n+p.length+10

theorem eval_source_execution (p : Program) (hq : lookup p 150=some queryBody)
    (he : lookup p 151=some evalBody) {n : Nat} (a : TwoSAT.AssignmentData n) (atom : TwoSAT.Atom n) :
    ∃ ticks, Eval p [assignmentVal a,atomVal atom] (.call 151 [.var 0,.var 1])
      (boolVal (TwoSAT.evalDataC a atom).1) ticks ∧ ticks≤evalFactor p n*(TwoSAT.evalDataC a atom).2 := by
  have hb := eval_body_execution p hq a atom
  have hargs : Evals p [assignmentVal a,atomVal atom] [.var 0,.var 1]
      [assignmentVal a,atomVal atom] 6 := Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have h := Eval.call hargs he hb
  refine ⟨_,h,?_⟩
  have ht := atomTime_source_bound p a atom
  have hpos : 1≤(TwoSAT.evalDataC a atom).2 := by
    cases atom <;> simp [TwoSAT.evalDataC,TwoSAT.AssignmentData.queryDataC_exact,a.query_cost]
  unfold evalFactor
  nlinarith

def clauseChoice : Expr := .ite (.var 1) (.lit 1) (.var 0)
def clauseBody : Expr :=
  .letE (.call 151 [.var 0,.fst (.var 1)])
    (.letE (.call 151 [.var 1,.snd (.var 2)]) clauseChoice)

def clauseTime (p : Program) {n : Nat} (a : TwoSAT.AssignmentData n) (cl : TwoSAT.Clause n) : Nat :=
  atomTime p a cl.1+atomTime p a cl.2+2*p.length+20+
    (if (TwoSAT.evalDataC a cl.1).1 then 6 else 4)

private theorem clause_choice_execution (p : Program) (env : List Value) (left right : Bool) :
    Eval p (boolVal right::boolVal left::env) clauseChoice (boolVal (left||right)) (if left then 6 else 4) := by
  cases left with
  | false =>
    have hc : Eval p (boolVal right::boolVal false::env) (.var 1) (.nat 0) 2 := Eval.var rfl
    have hr : Eval p (boolVal right::boolVal false::env) (.var 0) (boolVal right) 1 := Eval.var rfl
    simpa [clauseChoice,boolVal] using Eval.ite_zero (yes := .lit 1) hc hr
  | true =>
    have hc : Eval p (boolVal right::boolVal true::env) (.var 1) (.nat 1) 2 := Eval.var rfl
    have h := Eval.ite_pos (no := .var 0) (by decide : (1 : Nat)≠0) hc (Eval.lit _ 1)
    simpa [clauseChoice,boolVal,Nat.size_one] using h

theorem clause_body_execution (p : Program) (hq : lookup p 150=some queryBody)
    (he : lookup p 151=some evalBody) {n : Nat} (a : TwoSAT.AssignmentData n) (cl : TwoSAT.Clause n) :
    Eval p [assignmentVal a,clauseVal cl] clauseBody (boolVal (TwoSAT.clauseDataC a cl).1) (clauseTime p a cl) := by
  have hfirst := eval_body_execution p hq a cl.1
  have ha1 : Evals p [assignmentVal a,clauseVal cl] [.var 0,.fst (.var 1)]
      [assignmentVal a,atomVal cl.1] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
  have hp := Eval.call ha1 he hfirst
  have hsecond := eval_body_execution p hq a cl.2
  have ha2 : Evals p [boolVal (TwoSAT.evalDataC a cl.1).1,assignmentVal a,clauseVal cl]
      [.var 1,.snd (.var 2)] [assignmentVal a,atomVal cl.2] 9 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
  have hqcall := Eval.call ha2 he hsecond
  have hchoice := clause_choice_execution p [assignmentVal a,clauseVal cl]
    (TwoSAT.evalDataC a cl.1).1 (TwoSAT.evalDataC a cl.2).1
  have h := Eval.letE hp (Eval.letE hqcall hchoice)
  convert h using 1 <;> simp [clauseBody,clauseTime,TwoSAT.clauseDataC] <;> ring

def clauseFactor (p : Program) (n : Nat) : Nat := atomFactor p n+2*p.length+40

theorem clauseTime_source_bound (p : Program) {n : Nat} (a : TwoSAT.AssignmentData n)
    (cl : TwoSAT.Clause n) : clauseTime p a cl≤clauseFactor p n*(TwoSAT.clauseDataC a cl).2 := by
  have hp := atomTime_source_bound p a cl.1
  have hq := atomTime_source_bound p a cl.2
  have hchoose : (if (TwoSAT.evalDataC a cl.1).1 then 6 else 4)≤6 := by split <;> omega
  unfold clauseTime clauseFactor TwoSAT.clauseDataC
  nlinarith

def satisfiesStep : Expr :=
  .letE (.call 152 [.var 0,.fst (.var 1)])
    (.ite (.var 0) (.call 153 [.var 1,.snd (.var 2)]) (.lit 0))
def satisfiesBody : Expr := .ite (.isnil (.var 1)) (.lit 1) satisfiesStep

def satisfiesTime (p : Program) {n : Nat} (a : TwoSAT.AssignmentData n) : TwoSAT.Formula n → Nat
  | [] => 7
  | cl::rest => if (TwoSAT.clauseDataC a cl).1 then
      clauseTime p a cl+satisfiesTime p a rest+2*p.length+26
    else clauseTime p a cl+p.length+16

theorem satisfies_body_execution (p : Program) (hq : lookup p 150=some queryBody)
    (he : lookup p 151=some evalBody) (hc : lookup p 152=some clauseBody)
    (hs : lookup p 153=some satisfiesBody) {n : Nat}
    (a : TwoSAT.AssignmentData n) (f : TwoSAT.Formula n) :
    Eval p [assignmentVal a,formulaVal f] satisfiesBody (boolVal (TwoSAT.satisfiesDataC a f).1)
      (satisfiesTime p a f) := by
  induction f with
  | nil =>
    have ht : Eval p [assignmentVal a,formulaVal (n := n) []] (.isnil (.var 1)) (.nat 1) 3 :=
      Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := satisfiesStep) (by decide : (1 : Nat)≠0) ht (Eval.lit _ 1)
    simpa [satisfiesBody,satisfiesTime,TwoSAT.satisfiesDataC,boolVal,Nat.size_one] using h
  | cons cl rest ih =>
    have hcb := clause_body_execution p hq he a cl
    have hca : Evals p [assignmentVal a,formulaVal (cl::rest)] [.var 0,.fst (.var 1)]
        [assignmentVal a,clauseVal cl] 7 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
    have hcall := Eval.call hca hc hcb
    have ht : Eval p [assignmentVal a,formulaVal (cl::rest)] (.isnil (.var 1)) (.nat 0) 3 :=
      Eval.isnil_pair (Eval.var rfl)
    cases hfirst : (TwoSAT.clauseDataC a cl).1 with
    | false =>
      have hcond : Eval p [boolVal false,assignmentVal a,formulaVal (cl::rest)] (.var 0) (.nat 0) 1 :=
        Eval.var rfl
      have hfinish := Eval.ite_zero (yes := .call 153 [.var 1,.snd (.var 2)]) hcond
        (Eval.lit [boolVal false,assignmentVal a,formulaVal (cl::rest)] 0)
      rw [hfirst] at hcall
      have h := Eval.ite_zero (yes := .lit 1) ht (Eval.letE hcall hfinish)
      convert h using 1 <;> simp [satisfiesBody,satisfiesStep,satisfiesTime,TwoSAT.satisfiesDataC,hfirst,boolVal] <;> ring
    | true =>
      have hrargs : Evals p [boolVal true,assignmentVal a,formulaVal (cl::rest)]
          [.var 1,.snd (.var 2)] [assignmentVal a,formulaVal rest] 9 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
      have hr := Eval.call hrargs hs ih
      have hcond : Eval p [boolVal true,assignmentVal a,formulaVal (cl::rest)] (.var 0) (.nat 1) 1 := Eval.var rfl
      have hfinish := Eval.ite_pos (no := .lit 0) (by decide : (1 : Nat)≠0) hcond hr
      rw [hfirst] at hcall
      have h := Eval.ite_zero (yes := .lit 1) ht (Eval.letE hcall hfinish)
      convert h using 1 <;> simp [satisfiesBody,satisfiesStep,satisfiesTime,TwoSAT.satisfiesDataC,hfirst,boolVal,Nat.size_one] <;> ring

def satisfiesFactor (p : Program) (n : Nat) : Nat := clauseFactor p n+2*p.length+40

theorem satisfiesTime_source_bound (p : Program) {n : Nat} (a : TwoSAT.AssignmentData n)
    (f : TwoSAT.Formula n) : satisfiesTime p a f≤satisfiesFactor p n*(TwoSAT.satisfiesDataC a f).2 := by
  induction f with
  | nil => simp [satisfiesTime,TwoSAT.satisfiesDataC,satisfiesFactor,clauseFactor]
  | cons cl rest ih =>
    have hc := clauseTime_source_bound p a cl
    simp only [satisfiesTime,TwoSAT.satisfiesDataC]
    cases hfirst : (TwoSAT.clauseDataC a cl).1 <;> simp only [hfirst,ite_false,ite_true,Bool.false_eq_true]
    · unfold satisfiesFactor at *
      nlinarith
    · unfold satisfiesFactor at *
      nlinarith

theorem satisfies_source_execution (p : Program) (hq : lookup p 150=some queryBody)
    (he : lookup p 151=some evalBody) (hc : lookup p 152=some clauseBody)
    (hs : lookup p 153=some satisfiesBody) {n : Nat}
    (a : TwoSAT.AssignmentData n) (f : TwoSAT.Formula n) :
    ∃ ticks, Eval p [assignmentVal a,formulaVal f] (.call 153 [.var 0,.var 1])
      (boolVal (TwoSAT.satisfiesDataC a f).1) ticks ∧
      ticks≤(satisfiesFactor p n+p.length+10)*(TwoSAT.satisfiesDataC a f).2 := by
  have hb := satisfies_body_execution p hq he hc hs a f
  have hargs : Evals p [assignmentVal a,formulaVal f] [.var 0,.var 1]
      [assignmentVal a,formulaVal f] 6 := Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have h := Eval.call hargs hs hb
  refine ⟨_,h,?_⟩
  have ht := satisfiesTime_source_bound p a f
  have hpos : 1≤(TwoSAT.satisfiesDataC a f).2 := by
    cases f with
    | nil => rfl
    | cons cl rest => simp only [TwoSAT.satisfiesDataC]; split <;> omega
  nlinarith

def satProgram : Program := [(150,queryBody),(151,evalBody),(152,clauseBody),(153,satisfiesBody)]

theorem closed_satisfies_execution {n : Nat} (a : TwoSAT.AssignmentData n) (f : TwoSAT.Formula n) :
    ∃ ticks, Eval satProgram [assignmentVal a,formulaVal f] (.call 153 [.var 0,.var 1])
      (boolVal (TwoSAT.satisfiesDataC a f).1) ticks ∧
      ticks≤(satisfiesFactor satProgram n+satProgram.length+10)*(TwoSAT.satisfiesDataC a f).2 :=
  satisfies_source_execution satProgram rfl rfl rfl rfl a f

theorem closed_satisfies_polynomial {n : Nat} (a : TwoSAT.AssignmentData n) (f : TwoSAT.Formula n) :
    ∃ ticks, Eval satProgram [assignmentVal a,formulaVal f] (.call 153 [.var 0,.var 1])
      (boolVal (TwoSAT.satisfiesDataC a f).1) ticks ∧
      ticks≤(satisfiesFactor satProgram n+satProgram.length+10)*(f.length*(2*n+7)+1) := by
  obtain ⟨ticks,ht,hbound⟩ := closed_satisfies_execution a f
  have hs := TwoSAT.satisfiesC_bound a.query n (by
    intro v
    rw [a.query_cost]
    have hv := v.isLt
    omega) f
  rw [←TwoSAT.satisfiesDataC_exact] at hs
  exact ⟨ticks,ht,hbound.trans (Nat.mul_le_mul_left _ hs)⟩

end SmallDiameterColoring.SIM14.SAT
