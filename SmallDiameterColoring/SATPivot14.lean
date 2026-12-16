import SmallDiameterColoring.SATEvaluation14

namespace SmallDiameterColoring.SIM14.SAT

open Arithmetic

def roleVal {n : Nat} : TwoSAT.Role n → Value
  | .rest atom => .pair (.nat 0) (atomVal atom)
  | .pivot b => .pair (.nat 1) (boolVal b)

def pieceVal {n : Nat} : TwoSAT.Piece n → Value
  | .base cl => .pair (.nat 0) (clauseVal cl)
  | .positive atom => .pair (.nat 1) (atomVal atom)
  | .negative atom => .pair (.nat 2) (atomVal atom)
  | .taut => .pair (.nat 3) .nil

def lowerNonzero : Expr :=
  .pair (.lit 0) (.pair (.lit 1)
    (.pair (.bin .sub (.fst (.snd (.var 0))) (.lit 1)) (.snd (.snd (.var 0)))))
def lowerLiteral : Expr :=
  .ite (.bin .eq (.fst (.snd (.var 0))) (.lit 0))
    (.pair (.lit 1) (.snd (.snd (.var 0)))) lowerNonzero
def lowerBody : Expr :=
  .ite (.bin .eq (.fst (.var 0)) (.lit 0)) (.pair (.lit 0) (.var 0)) lowerLiteral

def lowerTime {n : Nat} : TwoSAT.Atom (n+1) → Nat
  | .constant _ => 8+scalarCost .eq 0 0
  | .literal v _ => if v.val=0 then 16+scalarCost .eq 1 0+scalarCost .eq 0 0
    else 23+scalarCost .eq 1 0+scalarCost .eq v.val 0+scalarCost .sub v.val 1

theorem lower_body_execution (p : Program) {n : Nat} (atom : TwoSAT.Atom (n+1)) :
    Eval p [atomVal atom] lowerBody (roleVal (TwoSAT.lowerC atom).1) (lowerTime atom) := by
  cases atom with
  | constant b =>
    have hc : Eval p [atomVal (n := n+1) (.constant b)]
        (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat 1) (3+scalarCost .eq 0 0) := by
      simpa [evalOp] using Eval.bin BinOp.eq
        (Eval.fst (Eval.var (p := p) (rfl : ([atomVal (n := n+1) (.constant b)] : List Value)[0]?=
          some (atomVal (n := n+1) (.constant b))))) (Eval.lit _ 0)
    have hv : Eval p [atomVal (n := n+1) (.constant b)] (.pair (.lit 0) (.var 0))
        (roleVal (n := n) (.rest (.constant b))) 3 := by
      simpa [roleVal,atomVal] using Eval.pair (Eval.lit (p := p) [atomVal (n := n+1) (.constant b)] 0)
        (Eval.var (rfl : ([atomVal (n := n+1) (.constant b)] : List Value)[0]?=
          some (atomVal (n := n+1) (.constant b))))
    have h := Eval.ite_pos (no := lowerLiteral) (by decide : (1 : Nat)≠0) hc hv
    convert h using 1 <;> simp [lowerBody,lowerTime,TwoSAT.lowerC,Nat.size_one] <;> omega
  | literal v b =>
    refine Fin.cases ?_ (fun u => ?_) v
    · have hc : Eval p [atomVal (.literal (0 : Fin (n+1)) b)]
          (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat 0) (3+scalarCost .eq 1 0) := by
        simpa [evalOp] using Eval.bin BinOp.eq
          (Eval.fst (Eval.var (p := p) (rfl : ([atomVal (.literal (0 : Fin (n+1)) b)] : List Value)[0]?=
            some (atomVal (.literal (0 : Fin (n+1)) b))))) (Eval.lit _ 0)
      have hz : Eval p [atomVal (.literal (0 : Fin (n+1)) b)]
          (.bin .eq (.fst (.snd (.var 0))) (.lit 0)) (.nat 1) (4+scalarCost .eq 0 0) := by
        simpa [evalOp] using Eval.bin BinOp.eq
          (Eval.fst (Eval.snd (Eval.var (p := p) (rfl : ([atomVal (.literal (0 : Fin (n+1)) b)] : List Value)[0]?=
            some (atomVal (.literal (0 : Fin (n+1)) b)))))) (Eval.lit _ 0)
      have hv : Eval p [atomVal (.literal (0 : Fin (n+1)) b)] (.pair (.lit 1) (.snd (.snd (.var 0))))
          (roleVal (n := n) (.pivot b)) 6 := by
        simpa [roleVal,atomVal,Nat.size_one] using
          Eval.pair (Eval.lit (p := p) [atomVal (.literal (0 : Fin (n+1)) b)] 1)
            (Eval.snd (Eval.snd (Eval.var (rfl : ([atomVal (.literal (0 : Fin (n+1)) b)] : List Value)[0]?=
              some (atomVal (.literal (0 : Fin (n+1)) b))))))
      have h := Eval.ite_zero (yes := .pair (.lit 0) (.var 0)) hc
        (Eval.ite_pos (no := lowerNonzero) (by decide : (1 : Nat)≠0) hz hv)
      convert h using 1 <;> simp [lowerBody,lowerLiteral,lowerTime,TwoSAT.lowerC,Nat.size_one] <;> ring
    · have hc : Eval p [atomVal (.literal u.succ b)]
          (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat 0) (3+scalarCost .eq 1 0) := by
        simpa [evalOp] using Eval.bin BinOp.eq
          (Eval.fst (Eval.var (p := p) (rfl : ([atomVal (.literal u.succ b)] : List Value)[0]?=
            some (atomVal (.literal u.succ b))))) (Eval.lit _ 0)
      have hz : Eval p [atomVal (.literal u.succ b)]
          (.bin .eq (.fst (.snd (.var 0))) (.lit 0)) (.nat 0) (4+scalarCost .eq (u.val+1) 0) := by
        simpa [evalOp] using Eval.bin BinOp.eq
          (Eval.fst (Eval.snd (Eval.var (p := p) (rfl : ([atomVal (.literal u.succ b)] : List Value)[0]?=
            some (atomVal (.literal u.succ b)))))) (Eval.lit _ 0)
      have hd : Eval p [atomVal (.literal u.succ b)]
          (.bin .sub (.fst (.snd (.var 0))) (.lit 1)) (.nat u.val) (5+scalarCost .sub (u.val+1) 1) := by
        simpa [evalOp] using Eval.bin BinOp.sub
          (Eval.fst (Eval.snd (Eval.var (p := p) (rfl : ([atomVal (.literal u.succ b)] : List Value)[0]?=
            some (atomVal (.literal u.succ b)))))) (Eval.lit _ 1)
      have hb : Eval p [atomVal (.literal u.succ b)] (.snd (.snd (.var 0))) (boolVal b) 3 :=
        Eval.snd (Eval.snd (Eval.var rfl))
      have hv := Eval.pair (Eval.lit (p := p) [atomVal (.literal u.succ b)] 0)
        (Eval.pair (Eval.lit _ 1) (Eval.pair hd hb))
      have h := Eval.ite_zero (yes := .pair (.lit 0) (.var 0)) hc
        (Eval.ite_zero (yes := .pair (.lit 1) (.snd (.snd (.var 0)))) hz hv)
      convert h using 1 <;> simp [lowerBody,lowerLiteral,lowerNonzero,lowerTime,TwoSAT.lowerC,roleVal,atomVal] <;> ring

def lowerBudget (n : Nat) : Nat := 100+5*scalarCeiling (n+2)

theorem lowerTime_bound {n : Nat} (atom : TwoSAT.Atom (n+1)) : lowerTime atom≤lowerBudget n := by
  cases atom with
  | constant b => norm_num [lowerTime,scalarCost,evalOp,lowerBudget]; omega
  | literal v b =>
    have hv := v.isLt
    have h0 : scalarCost .eq 1 0≤scalarCeiling (n+2) := by
      apply scalarCost_bound .eq _ _ (n+2+2) <;> simp [evalOp]
    have h1 : scalarCost .eq v.val 0≤scalarCeiling (n+2) := by
      apply scalarCost_bound .eq _ _ (n+2+2)
      · omega
      · omega
      · change (if v.val=0 then 1 else 0)≤n+2+2
        split <;> omega
    have hs : scalarCost .sub v.val 1≤scalarCeiling (n+2) := by
      apply scalarCost_bound .sub _ _ (n+2+2)
      · omega
      · omega
      · change v.val-1≤n+2+2
        omega
    simp only [lowerTime]
    unfold lowerBudget
    by_cases hz : v.val=0
    · rw [if_pos hz]
      norm_num [scalarCost,evalOp]
      omega
    · rw [if_neg hz]
      omega

def combineRoles {n : Nat} : TwoSAT.Role n → TwoSAT.Role n → TwoSAT.Piece n
  | .rest p,.rest q => .base (p,q)
  | .pivot true,.rest q | .rest q,.pivot true => .positive q
  | .pivot false,.rest q | .rest q,.pivot false => .negative q
  | .pivot true,.pivot true => .positive (.constant false)
  | .pivot false,.pivot false => .negative (.constant false)
  | _,_ => .taut

def splitBothPivots : Expr :=
  .ite (.bin .eq (.snd (.var 1)) (.snd (.var 0)))
    (.ite (.snd (.var 1)) (.pair (.lit 1) (.pair (.lit 0) (.lit 0)))
      (.pair (.lit 2) (.pair (.lit 0) (.lit 0))))
    (.pair (.lit 3) .nil)
def splitRightPivot : Expr :=
  .ite (.snd (.var 0)) (.pair (.lit 1) (.snd (.var 1))) (.pair (.lit 2) (.snd (.var 1)))
def splitLeftPivot : Expr :=
  .ite (.snd (.var 1)) (.pair (.lit 1) (.snd (.var 0))) (.pair (.lit 2) (.snd (.var 0)))
def splitAfter : Expr :=
  .ite (.bin .eq (.fst (.var 1)) (.lit 0))
    (.ite (.bin .eq (.fst (.var 0)) (.lit 0))
      (.pair (.lit 0) (.pair (.snd (.var 1)) (.snd (.var 0)))) splitRightPivot)
    (.ite (.bin .eq (.fst (.var 0)) (.lit 0)) splitLeftPivot splitBothPivots)
def splitBody : Expr :=
  .letE (.call 155 [.fst (.var 0)]) (.letE (.call 155 [.snd (.var 1)]) splitAfter)

-- A private proof certificate producer for the same shared Expr syntax.
-- Reached calls return none: no source routine or callback is evaluated here.
private def staticEval (env : List Value) : Expr → Option (Value × Nat)
  | .var i => (env[i]?).map fun v => (v,i+1)
  | .lit n => some (.nat n,n.size+1)
  | .nil => some (.nil,1)
  | .pair a b => match staticEval env a,staticEval env b with
    | some (v,ta),some (w,tb) => some (.pair v w,ta+tb+1)
    | _,_ => none
  | .fst e => match staticEval env e with
    | some (.pair v _,t) => some (v,t+1)
    | _ => none
  | .snd e => match staticEval env e with
    | some (.pair _ w,t) => some (w,t+1)
    | _ => none
  | .isnil e => match staticEval env e with
    | some (.nil,t) => some (.nat 1,t+1)
    | some (_,t) => some (.nat 0,t+1)
    | _ => none
  | .bin op a b => match staticEval env a,staticEval env b with
    | some (.nat x,ta),some (.nat y,tb) => some (.nat (evalOp op x y),ta+tb+scalarCost op x y)
    | _,_ => none
  | .ite c yes no => match staticEval env c with
    | some (.nat k,tc) =>
      if k=0 then (staticEval env no).map fun r => (r.1,tc+r.2+1)
      else (staticEval env yes).map fun r => (r.1,tc+r.2+k.size+1)
    | _ => none
  | .letE e body => match staticEval env e with
    | some (v,te) => (staticEval (v::env) body).map fun r => (r.1,te+r.2+1)
    | _ => none
  | .call _ _ => none

private theorem staticEval_sound (p : Program) (env : List Value) (e : Expr) (v : Value) (t : Nat)
    (h : staticEval env e=some (v,t)) : Eval p env e v t := by
  cases e with
  | var i =>
    cases he : env[i]? with
    | none => simp [staticEval,he] at h
    | some w =>
      simp only [staticEval,he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact Eval.var he
  | lit n => cases h; exact Eval.lit _ _
  | nil => cases h; exact Eval.nil _
  | pair a b =>
    cases ha : staticEval env a with
    | none => simp [staticEval,ha] at h
    | some ra =>
      rcases ra with ⟨va,ta⟩
      cases hb : staticEval env b with
      | none => simp [staticEval,ha,hb] at h
      | some rb =>
        rcases rb with ⟨vb,tb⟩
        simp only [staticEval,ha,hb,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.pair (staticEval_sound p env a _ _ ha) (staticEval_sound p env b _ _ hb)
  | fst e =>
    cases he : staticEval env e with
    | none => simp [staticEval,he] at h
    | some r =>
      rcases r with ⟨value,t0⟩
      cases value with
      | nat n => simp [staticEval,he] at h
      | nil => simp [staticEval,he] at h
      | pair a b =>
        simp only [staticEval,he,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.fst (staticEval_sound p env e _ _ he)
  | snd e =>
    cases he : staticEval env e with
    | none => simp [staticEval,he] at h
    | some r =>
      rcases r with ⟨value,t0⟩
      cases value with
      | nat n => simp [staticEval,he] at h
      | nil => simp [staticEval,he] at h
      | pair a b =>
        simp only [staticEval,he,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.snd (staticEval_sound p env e _ _ he)
  | isnil e =>
    cases he : staticEval env e with
    | none => simp [staticEval,he] at h
    | some r =>
      rcases r with ⟨value,t0⟩
      cases value with
      | nil =>
        simp only [staticEval,he,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.isnil_nil (staticEval_sound p env e _ _ he)
      | nat n =>
        simp only [staticEval,he,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.isnil_nat (staticEval_sound p env e _ _ he)
      | pair a b =>
        simp only [staticEval,he,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.isnil_pair (staticEval_sound p env e _ _ he)
  | bin op a b =>
    cases ha : staticEval env a with
    | none => simp [staticEval,ha] at h
    | some ra =>
      rcases ra with ⟨va,ta⟩
      cases va with
      | nil => simp [staticEval,ha] at h
      | pair x y => simp [staticEval,ha] at h
      | nat x =>
        cases hb : staticEval env b with
        | none => simp [staticEval,ha,hb] at h
        | some rb =>
          rcases rb with ⟨vb,tb⟩
          cases vb with
          | nil => simp [staticEval,ha,hb] at h
          | pair x y => simp [staticEval,ha,hb] at h
          | nat y =>
            simp only [staticEval,ha,hb,Option.some.injEq,Prod.mk.injEq] at h
            rcases h with ⟨rfl,rfl⟩
            exact Eval.bin op (staticEval_sound p env a _ _ ha) (staticEval_sound p env b _ _ hb)
  | ite c yes no =>
    cases hc : staticEval env c with
    | none => simp [staticEval,hc] at h
    | some rc =>
      rcases rc with ⟨vc,tc⟩
      cases vc with
      | nil => simp [staticEval,hc] at h
      | pair x y => simp [staticEval,hc] at h
      | nat k =>
        by_cases hk : k=0
        · subst k
          cases hn : staticEval env no with
          | none => simp [staticEval,hc,hn] at h
          | some rn =>
            rcases rn with ⟨vn,tn⟩
            simp only [staticEval,hc,ite_true,hn,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
            rcases h with ⟨rfl,rfl⟩
            exact Eval.ite_zero (staticEval_sound p env c _ _ hc) (staticEval_sound p env no _ _ hn)
        · cases hy : staticEval env yes with
          | none => simp [staticEval,hc,hy,hk] at h
          | some ry =>
            rcases ry with ⟨vy,ty⟩
            simp only [staticEval,hc,if_neg hk,hy,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
            rcases h with ⟨rfl,rfl⟩
            exact Eval.ite_pos hk (staticEval_sound p env c _ _ hc) (staticEval_sound p env yes _ _ hy)
  | letE e body =>
    cases he : staticEval env e with
    | none => simp [staticEval,he] at h
    | some re =>
      rcases re with ⟨ve,te⟩
      cases hb : staticEval (ve::env) body with
      | none => simp [staticEval,he,hb] at h
      | some rb =>
        rcases rb with ⟨vb,tb⟩
        simp only [staticEval,he,hb,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Eval.letE (staticEval_sound p env e _ _ he) (staticEval_sound p (ve::env) body _ _ hb)
  | call label args => simp [staticEval] at h
termination_by sizeOf e
decreasing_by all_goals subst_vars <;> simp_wf <;> omega


@[simp] private theorem sizeTwo : Nat.size 2=2 := by
  change Nat.size (Nat.bit false 1)=2
  rw [Nat.size_bit (by decide : Nat.bit false 1≠0),Nat.size_one]

@[simp] private theorem sizeThree : Nat.size 3=2 := by
  change Nat.size (Nat.bit true 1)=2
  rw [Nat.size_bit (by decide : Nat.bit true 1≠0),Nat.size_one]

theorem splitAfter_execution (p : Program) {n : Nat} (left right : TwoSAT.Role n) (cl : Value) :
    ∃ t, Eval p [roleVal right,roleVal left,cl] splitAfter (pieceVal (combineRoles left right)) t ∧ t≤500 := by
  suffices h : ∃ t, staticEval [roleVal right,roleVal left,cl] splitAfter=
      some (pieceVal (combineRoles left right),t) ∧ t≤500 by
    obtain ⟨t,he,hb⟩ := h
    exact ⟨t,staticEval_sound p _ _ _ _ he,hb⟩
  cases left with
  | rest a =>
    cases right with
    | rest b =>
      norm_num [staticEval,splitAfter,splitRightPivot,splitLeftPivot,splitBothPivots,
        combineRoles,pieceVal,roleVal,clauseVal,scalarCost,evalOp]
    | pivot b =>
      cases b <;> norm_num [staticEval,splitAfter,splitRightPivot,splitLeftPivot,splitBothPivots,
        combineRoles,pieceVal,roleVal,boolVal,scalarCost,evalOp]
  | pivot a =>
    cases a <;> cases right with
    | rest b =>
      all_goals norm_num [staticEval,splitAfter,splitRightPivot,splitLeftPivot,splitBothPivots,
        combineRoles,pieceVal,roleVal,boolVal,scalarCost,evalOp]
    | pivot b =>
      all_goals cases b <;> norm_num [staticEval,splitAfter,splitRightPivot,splitLeftPivot,splitBothPivots,
        combineRoles,pieceVal,roleVal,boolVal,atomVal,scalarCost,evalOp]

def splitBudget (p : Program) (n : Nat) : Nat := 2*lowerBudget n+2*p.length+600

theorem split_body_execution (p : Program) (hl : lookup p 155=some lowerBody)
    {n : Nat} (cl : TwoSAT.Clause (n+1)) :
    ∃ t, Eval p [clauseVal cl] splitBody (pieceVal (TwoSAT.splitClauseC cl).1) t ∧ t≤splitBudget p n := by
  have hl1 := lower_body_execution p cl.1
  have ha1 : Evals p [clauseVal cl] [.fst (.var 0)] [atomVal cl.1] 4 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _)
  have h1 := Eval.call ha1 hl hl1
  have hl2 := lower_body_execution p cl.2
  have ha2 : Evals p [roleVal (TwoSAT.lowerC cl.1).1,clauseVal cl]
      [.snd (.var 1)] [atomVal cl.2] 5 :=
    Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)
  have h2 := Eval.call ha2 hl hl2
  obtain ⟨tail,ht,hbound⟩ := splitAfter_execution p (TwoSAT.lowerC cl.1).1 (TwoSAT.lowerC cl.2).1 (clauseVal cl)
  have h := Eval.letE h1 (Eval.letE h2 ht)
  have hv : pieceVal (combineRoles (TwoSAT.lowerC cl.1).1 (TwoSAT.lowerC cl.2).1)=
      pieceVal (TwoSAT.splitClauseC cl).1 := rfl
  rw [hv] at h
  refine ⟨_,h,?_⟩
  have hb1 := lowerTime_bound cl.1
  have hb2 := lowerTime_bound cl.2
  unfold splitBudget
  omega

def positiveAfter : Expr :=
  .ite (.bin .eq (.fst (.var 1)) (.lit 1)) (.pair (.snd (.var 1)) (.var 0)) (.var 0)
def positivesBody : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.letE (.call 156 [.fst (.var 0)])
      (.letE (.call 157 [.snd (.var 1)]) positiveAfter))

def positiveList {n : Nat} (piece : TwoSAT.Piece n) (rest : List (TwoSAT.Atom n)) : List (TwoSAT.Atom n) :=
  match piece with | .positive a => a::rest | _ => rest

theorem positiveAfter_execution (p : Program) {n : Nat} (piece : TwoSAT.Piece n)
    (rest : List (TwoSAT.Atom n)) (f : Value) :
    ∃ t, Eval p [listVal (rest.map atomVal),pieceVal piece,f] positiveAfter
      (listVal ((positiveList piece rest).map atomVal)) t ∧ t≤100 := by
  suffices h : ∃ t, staticEval [listVal (rest.map atomVal),pieceVal piece,f] positiveAfter=
      some (listVal ((positiveList piece rest).map atomVal),t) ∧ t≤100 by
    obtain ⟨t,he,hb⟩ := h
    exact ⟨t,staticEval_sound p _ _ _ _ he,hb⟩
  cases piece <;> norm_num [staticEval,positiveAfter,positiveList,pieceVal,scalarCost,evalOp,listVal]

def positiveFactor (p : Program) (n : Nat) : Nat := splitBudget p n+2*p.length+150

theorem positives_body_execution (p : Program) (hl : lookup p 155=some lowerBody)
    (hs : lookup p 156=some splitBody) (hp : lookup p 157=some positivesBody)
    {n : Nat} (f : TwoSAT.Formula (n+1)) :
    ∃ t, Eval p [formulaVal f] positivesBody (listVal ((TwoSAT.positivesC f).1.map atomVal)) t ∧
      t≤(f.length+1)*positiveFactor p n := by
  induction f with
  | nil =>
    have hc : Eval p [formulaVal (n := n+1) []] (.isnil (.var 0)) (.nat 1) 2 :=
      Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call 156 [.fst (.var 0)])
      (.letE (.call 157 [.snd (.var 1)]) positiveAfter)) (by decide : (1 : Nat)≠0) hc (Eval.nil _)
    refine ⟨5,?_,?_⟩
    · simpa [positivesBody,TwoSAT.positivesC,Costed.filterMapM,listVal] using h
    · simp [positiveFactor,splitBudget,Nat.size_one]
  | cons cl rest ih =>
    obtain ⟨tc,htc,hbc⟩ := split_body_execution p hl cl
    have hac : Evals p [formulaVal (cl::rest)] [.fst (.var 0)] [clauseVal cl] 4 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _)
    have hcall := Eval.call hac hs htc
    obtain ⟨tr,htr,hbr⟩ := ih
    have har : Evals p [pieceVal (TwoSAT.splitClauseC cl).1,formulaVal (cl::rest)]
        [.snd (.var 1)] [formulaVal rest] 5 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)
    have hrcall := Eval.call har hp htr
    obtain ⟨ta,hta,hba⟩ := positiveAfter_execution p (TwoSAT.splitClauseC cl).1 (TwoSAT.positivesC rest).1 (formulaVal (cl::rest))
    have hv : positiveList (TwoSAT.splitClauseC cl).1 (TwoSAT.positivesC rest).1=
        (TwoSAT.positivesC (cl::rest)).1 := by
      cases he : (TwoSAT.splitClauseC cl).1 <;> simp [positiveList,TwoSAT.positivesC,Costed.filterMapM,he]
    rw [hv] at hta
    have hc : Eval p [formulaVal (cl::rest)] (.isnil (.var 0)) (.nat 0) 2 :=
      Eval.isnil_pair (Eval.var rfl)
    have h := Eval.ite_zero (yes := .nil) hc (Eval.letE hcall (Eval.letE hrcall hta))
    refine ⟨_,h,?_⟩
    unfold positiveFactor at *
    simp only [List.length_cons]
    nlinarith

theorem positives_source_cost_lower {n : Nat} (f : TwoSAT.Formula (n+1)) :
    f.length+1≤(TwoSAT.positivesC f).2 := by
  induction f with
  | nil => rfl
  | cons cl rest ih =>
    simp only [TwoSAT.positivesC,Costed.filterMapM,List.length_cons] at ih ⊢
    omega

theorem positives_source_execution (p : Program) (hl : lookup p 155=some lowerBody)
    (hs : lookup p 156=some splitBody) (hp : lookup p 157=some positivesBody)
    {n : Nat} (f : TwoSAT.Formula (n+1)) :
    ∃ t, Eval p [formulaVal f] (.call 157 [.var 0]) (listVal ((TwoSAT.positivesC f).1.map atomVal)) t ∧
      t≤(positiveFactor p n+p.length+10)*(TwoSAT.positivesC f).2 := by
  obtain ⟨t,ht,hb⟩ := positives_body_execution p hl hs hp f
  have hargs : Evals p [formulaVal f] [.var 0] [formulaVal f] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have h := Eval.call hargs hp ht
  refine ⟨_,h,?_⟩
  have hlower := positives_source_cost_lower f
  nlinarith

def atomsVal {n : Nat} (xs : List (TwoSAT.Atom n)) : Value := listVal (xs.map atomVal)

def atomsStep : Expr :=
  .letE (.call 151 [.var 0,.fst (.var 1)])
    (.ite (.var 0) (.call 154 [.var 1,.snd (.var 2)]) (.lit 0))
def atomsBody : Expr := .ite (.isnil (.var 1)) (.lit 1) atomsStep

def atomsTime (p : Program) {n : Nat} (a : TwoSAT.AssignmentData n) : List (TwoSAT.Atom n) → Nat
  | [] => 7
  | cl::rest => if (TwoSAT.evalDataC a cl).1 then
      atomTime p a cl+atomsTime p a rest+2*p.length+26
    else atomTime p a cl+p.length+16

theorem atoms_body_execution (p : Program) (hq : lookup p 150=some queryBody)
    (he : lookup p 151=some evalBody) (hs : lookup p 154=some atomsBody) {n : Nat}
    (a : TwoSAT.AssignmentData n) (f : List (TwoSAT.Atom n)) :
    Eval p [assignmentVal a,atomsVal f] atomsBody (boolVal (TwoSAT.atomsDataC a f).1)
      (atomsTime p a f) := by
  induction f with
  | nil =>
    have ht : Eval p [assignmentVal a,atomsVal (n := n) []] (.isnil (.var 1)) (.nat 1) 3 :=
      Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := atomsStep) (by decide : (1 : Nat)≠0) ht (Eval.lit _ 1)
    simpa [atomsBody,atomsTime,TwoSAT.atomsDataC,boolVal,Nat.size_one] using h
  | cons cl rest ih =>
    have hcb := eval_body_execution p hq a cl
    have hca : Evals p [assignmentVal a,atomsVal (cl::rest)] [.var 0,.fst (.var 1)]
        [assignmentVal a,atomVal cl] 7 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
    have hcall := Eval.call hca he hcb
    have ht : Eval p [assignmentVal a,atomsVal (cl::rest)] (.isnil (.var 1)) (.nat 0) 3 :=
      Eval.isnil_pair (Eval.var rfl)
    cases hfirst : (TwoSAT.evalDataC a cl).1 with
    | false =>
      have hcond : Eval p [boolVal false,assignmentVal a,atomsVal (cl::rest)] (.var 0) (.nat 0) 1 :=
        Eval.var rfl
      have hfinish := Eval.ite_zero (yes := .call 154 [.var 1,.snd (.var 2)]) hcond
        (Eval.lit [boolVal false,assignmentVal a,atomsVal (cl::rest)] 0)
      rw [hfirst] at hcall
      have h := Eval.ite_zero (yes := .lit 1) ht (Eval.letE hcall hfinish)
      convert h using 1 <;> simp [atomsBody,atomsStep,atomsTime,TwoSAT.atomsDataC,hfirst,boolVal] <;> ring
    | true =>
      have hrargs : Evals p [boolVal true,assignmentVal a,atomsVal (cl::rest)]
          [.var 1,.snd (.var 2)] [assignmentVal a,atomsVal rest] 9 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
      have hr := Eval.call hrargs hs ih
      have hcond : Eval p [boolVal true,assignmentVal a,atomsVal (cl::rest)] (.var 0) (.nat 1) 1 := Eval.var rfl
      have hfinish := Eval.ite_pos (no := .lit 0) (by decide : (1 : Nat)≠0) hcond hr
      rw [hfirst] at hcall
      have h := Eval.ite_zero (yes := .lit 1) ht (Eval.letE hcall hfinish)
      convert h using 1 <;> simp [atomsBody,atomsStep,atomsTime,TwoSAT.atomsDataC,hfirst,boolVal,Nat.size_one] <;> ring

def atomsFactor (p : Program) (n : Nat) : Nat := atomFactor p n+2*p.length+40

theorem atomsTime_source_bound (p : Program) {n : Nat} (a : TwoSAT.AssignmentData n)
    (f : List (TwoSAT.Atom n)) : atomsTime p a f≤atomsFactor p n*(TwoSAT.atomsDataC a f).2 := by
  induction f with
  | nil => simp [atomsTime,TwoSAT.atomsDataC,atomsFactor,atomFactor]
  | cons cl rest ih =>
    have hc := atomTime_source_bound p a cl
    simp only [atomsTime,TwoSAT.atomsDataC]
    cases hfirst : (TwoSAT.evalDataC a cl).1 <;> simp only [hfirst,ite_false,ite_true,Bool.false_eq_true]
    · unfold atomsFactor at *
      nlinarith
    · unfold atomsFactor at *
      nlinarith

theorem atoms_source_execution (p : Program) (hq : lookup p 150=some queryBody)
    (he : lookup p 151=some evalBody) (hs : lookup p 154=some atomsBody) {n : Nat}
    (a : TwoSAT.AssignmentData n) (f : List (TwoSAT.Atom n)) :
    ∃ ticks, Eval p [assignmentVal a,atomsVal f] (.call 154 [.var 0,.var 1])
      (boolVal (TwoSAT.atomsDataC a f).1) ticks ∧
      ticks≤(atomsFactor p n+p.length+10)*(TwoSAT.atomsDataC a f).2 := by
  have hb := atoms_body_execution p hq he hs a f
  have hargs : Evals p [assignmentVal a,atomsVal f] [.var 0,.var 1]
      [assignmentVal a,atomsVal f] 6 := Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have h := Eval.call hargs hs hb
  refine ⟨_,h,?_⟩
  have ht := atomsTime_source_bound p a f
  have hpos : 1≤(TwoSAT.atomsDataC a f).2 := by
    cases f with
    | nil => rfl
    | cons cl rest => simp only [TwoSAT.atomsDataC]; split <;> omega
  nlinarith



def pivotFinish : Expr := .bin .eq (.var 0) (.lit 0)
def pivotBody : Expr :=
  .letE (.call 157 [.var 1])
    (.letE (.call 154 [.var 1,.var 0]) pivotFinish)

theorem pivotFinish_execution (p : Program) (b : Bool) (env : List Value) :
    ∃ t, Eval p (boolVal b::env) pivotFinish (boolVal (!b)) t ∧ t≤100 := by
  suffices h : ∃ t, staticEval (boolVal b::env) pivotFinish=some (boolVal (!b),t) ∧ t≤100 by
    obtain ⟨t,he,hb⟩ := h
    exact ⟨t,staticEval_sound p _ _ _ _ he,hb⟩
  cases b <;> norm_num [staticEval,pivotFinish,boolVal,scalarCost,evalOp]

def pivotFactor (p : Program) (n : Nat) : Nat := positiveFactor p n+atomsFactor p n+2*p.length+200

theorem pivot_body_execution (p : Program) (hq : lookup p 150=some queryBody)
    (he : lookup p 151=some evalBody) (ha : lookup p 154=some atomsBody)
    (hl : lookup p 155=some lowerBody) (hs : lookup p 156=some splitBody)
    (hp : lookup p 157=some positivesBody) {n : Nat}
    (f : TwoSAT.Formula (n+1)) (a : TwoSAT.AssignmentData n) :
    ∃ t, Eval p [assignmentVal a,formulaVal f] pivotBody (boolVal (TwoSAT.pickPivotDataC f a).1) t ∧
      t≤pivotFactor p n*(TwoSAT.pickPivotDataC f a).2 := by
  obtain ⟨tp,htp,hbp⟩ := positives_body_execution p hl hs hp f
  have hap : Evals p [assignmentVal a,formulaVal f] [.var 1] [formulaVal f] 4 :=
    Evals.cons (Eval.var rfl) (Evals.nil _)
  have hcp := Eval.call hap hp htp
  have hta := atoms_body_execution p hq he ha a (TwoSAT.positivesC f).1
  have haa : Evals p [atomsVal (TwoSAT.positivesC f).1,assignmentVal a,formulaVal f]
      [.var 1,.var 0] [assignmentVal a,atomsVal (TwoSAT.positivesC f).1] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hca := Eval.call haa ha hta
  obtain ⟨tf,htf,hbf⟩ := pivotFinish_execution p (TwoSAT.atomsDataC a (TwoSAT.positivesC f).1).1
    [atomsVal (TwoSAT.positivesC f).1,assignmentVal a,formulaVal f]
  have h := Eval.letE hcp (Eval.letE hca htf)
  refine ⟨_,h,?_⟩
  have hbta := atomsTime_source_bound p a (TwoSAT.positivesC f).1
  have hbl := positives_source_cost_lower f
  unfold pivotFactor TwoSAT.pickPivotDataC
  nlinarith

def pivotProgram : Program := satProgram++[(154,atomsBody),(155,lowerBody),(156,splitBody),(157,positivesBody),(158,pivotBody)]

theorem closed_pivot_execution {n : Nat} (f : TwoSAT.Formula (n+1)) (a : TwoSAT.AssignmentData n) :
    ∃ t, Eval pivotProgram [assignmentVal a,formulaVal f] (.call 158 [.var 0,.var 1])
      (boolVal (TwoSAT.pickPivotDataC f a).1) t ∧
      t≤(pivotFactor pivotProgram n+pivotProgram.length+10)*(TwoSAT.pickPivotDataC f a).2 := by
  obtain ⟨t,ht,hb⟩ := pivot_body_execution pivotProgram rfl rfl rfl rfl rfl rfl f a
  have hargs : Evals pivotProgram [assignmentVal a,formulaVal f] [.var 0,.var 1]
      [assignmentVal a,formulaVal f] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hcall := Eval.call hargs (show lookup pivotProgram 158=some pivotBody from rfl) ht
  refine ⟨_,hcall,?_⟩
  have hpos : 1≤(TwoSAT.pickPivotDataC f a).2 := by
    change 1≤(TwoSAT.positivesC f).2+(TwoSAT.atomsDataC a (TwoSAT.positivesC f).1).2+2
    omega
  nlinarith


theorem pivotFactor_polynomial (n : Nat) :
    pivotFactor pivotProgram n+pivotProgram.length+10≤2000+20*scalarCeiling (n+2) := by
  have hm := scalarCeiling_mono n (n+2) (by omega)
  simp only [pivotFactor,positiveFactor,splitBudget,lowerBudget,atomsFactor,atomFactor,
    pivotProgram,satProgram,List.length_append,List.length_cons,List.length_nil]
  omega

theorem closed_pivot_polynomial {n : Nat} (f : TwoSAT.Formula (n+1)) (a : TwoSAT.AssignmentData n) :
    ∃ t, Eval pivotProgram [assignmentVal a,formulaVal f] (.call 158 [.var 0,.var 1])
      (boolVal (TwoSAT.pickPivotDataC f a).1) t ∧
      t≤(2000+20*scalarCeiling (n+2))*(f.length*(n+21)+10) := by
  obtain ⟨t,ht,hb⟩ := closed_pivot_execution f a
  have hs := TwoSAT.pickPivotC_bound f a.query (n+1) (by
    intro v
    rw [a.query_cost]
    have hv := v.isLt
    omega)
  rw [←TwoSAT.pickPivotDataC_exact] at hs
  refine ⟨t,ht,?_⟩
  have hh := Nat.mul_le_mul (pivotFactor_polynomial n) hs
  exact hb.trans (by simpa [Nat.add_assoc] using hh)

end SmallDiameterColoring.SIM14.SAT
