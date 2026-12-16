import SmallDiameterColoring.ParameterComposition15

namespace SmallDiameterColoring.SIM14.Parameters
open Arithmetic

def trialsAfterBody : Expr :=
  .ite (.bin .lt (.var 0) (.lit 2)) (.var 1)
    (.ite (.bin .eq (.bin .mod (.var 2) (.var 0)) (.lit 0)) (.lit 0) (.var 1))

def trialsBody : Expr :=
  .ite (.isnil (.var 1)) (.lit 1)
    (.letE (.call 110 [.var 0,.snd (.var 1)])
      (.letE (.fst (.var 2)) trialsAfterBody))

def trialPrimeBody : Expr :=
  .letE (.call rangeLabel [.var 0])
    (.letE (.call 110 [.var 1,.var 0])
      (.ite (.bin .le (.lit 2) (.var 2)) (.var 0) (.lit 0)))

def trialsFactor15 (p : Program) (M : Nat) : Nat := p.length+100+5*scalarCeiling (M+2)

theorem trialsAfter_execution (p : Program) (q d M : Nat) (b : Bool) (xs : List Nat)
    (hq : q≤M) (hd : d≤M) :
    ∃ t, Eval p [.nat d,boolVal b,.nat q,listVal (xs.map Value.nat)] trialsAfterBody
      (boolVal (Sampling.trialCheck q d && b)) t ∧ t≤13+3*scalarCeiling (M+2) := by
  let env := [Value.nat d,boolVal b,.nat q,listVal (xs.map Value.nat)]
  have sizeTwo : (2 : Nat).size=2 := by simpa using Nat.size_pow (n := 1)
  have small : Eval p env (.bin .lt (.var 0) (.lit 2))
      (.nat (if d<2 then 1 else 0)) (4+scalarCost .lt d 2) := by
    convert Eval.bin BinOp.lt (Eval.var (p := p) (rfl : env[0]?=some (.nat d))) (Eval.lit env 2) using 1 <;>
      simp [evalOp,sizeTwo]
  have tail : Eval p env (.var 1) (boolVal b) 2 := Eval.var rfl
  have hsc : scalarCost .lt d 2≤scalarCeiling (M+2) := by
    apply scalarCost_bound .lt d 2 (M+4) (by omega) (by omega)
    simp only [evalOp]; split <;> omega
  by_cases hsmall : d<2
  · have r := Eval.ite_pos
      (no := Expr.ite (.bin .eq (.bin .mod (.var 2) (.var 0)) (.lit 0)) (.lit 0) (.var 1))
      (by decide : (1 : Nat)≠0) (by simpa only [if_pos hsmall] using small) tail
    refine ⟨8+scalarCost .lt d 2,?_,by omega⟩
    convert r using 1 <;> simp [trialsAfterBody,Sampling.trialCheck,hsmall,Nat.size_one,boolVal] <;> omega
  · have modRun : Eval p env (.bin .mod (.var 2) (.var 0)) (.nat (q%d))
        (4+scalarCost .mod q d) := by
      convert Eval.bin BinOp.mod (Eval.var (p := p) (rfl : env[2]?=some (.nat q)))
        (Eval.var (p := p) (rfl : env[0]?=some (.nat d))) using 1 <;> simp [evalOp]
    have eqRun : Eval p env (.bin .eq (.bin .mod (.var 2) (.var 0)) (.lit 0))
        (.nat (if q%d=0 then 1 else 0))
        (5+scalarCost .mod q d+scalarCost .eq (q%d) 0) := by
      convert Eval.bin BinOp.eq modRun (Eval.lit env 0) using 1 <;> simp [evalOp] <;> omega
    have hmod : scalarCost .mod q d≤scalarCeiling (M+2) := by
      apply scalarCost_bound .mod q d (M+4) (by omega) (by omega)
      simp only [evalOp]; exact (Nat.mod_le _ _).trans (by omega)
    have heq : scalarCost .eq (q%d) 0≤scalarCeiling (M+2) := by
      apply scalarCost_bound .eq (q%d) 0 (M+4)
        ((Nat.mod_le _ _).trans (by omega)) (by omega)
      simp only [evalOp]; split <;> omega
    by_cases hz : q%d=0
    · have inner := Eval.ite_pos (no := Expr.var 1) (by decide : (1 : Nat)≠0)
        (by simpa only [if_pos hz] using eqRun) (Eval.lit (p := p) env 0)
      have r := Eval.ite_zero (yes := Expr.var 1) (by simpa only [if_neg hsmall] using small) inner
      refine ⟨13+scalarCost .lt d 2+scalarCost .mod q d+scalarCost .eq (q%d) 0,?_,by omega⟩
      convert r using 1 <;> (try simp [trialsAfterBody,Sampling.trialCheck,hsmall,hz,Nat.size_one,boolVal]) <;> omega
    · have inner := Eval.ite_zero (yes := Expr.lit 0) (by simpa only [if_neg hz] using eqRun) tail
      have r := Eval.ite_zero (yes := Expr.var 1) (by simpa only [if_neg hsmall] using small) inner
      refine ⟨13+scalarCost .lt d 2+scalarCost .mod q d+scalarCost .eq (q%d) 0,?_,by omega⟩
      convert r using 1 <;> (try simp [trialsAfterBody,Sampling.trialCheck,hsmall,hz,Nat.size_one,boolVal]) <;> omega

theorem trials_body_execution (p : Program) (hc : lookup p 110=some trialsBody)
    (q M : Nat) (xs : List Nat) (hq : q≤M) (hx : ∀ d∈xs,d≤M) :
    ∃ t, Eval p [.nat q,listVal (xs.map Value.nat)] trialsBody
      (boolVal (Sampling.trialsC q xs).1) t ∧ t≤(xs.length+1)*trialsFactor15 p M := by
  induction xs with
  | nil =>
    refine ⟨7,?_,by simp only [List.length_nil,Nat.zero_add,Nat.one_mul]; unfold trialsFactor15; omega⟩
    have h := Eval.ite_pos (no := Expr.letE (.call 110 [.var 0,.snd (.var 1)])
      (.letE (.fst (.var 2)) trialsAfterBody)) (by decide : (1 : Nat)≠0)
      (Eval.isnil_nil (Eval.var (p := p) (rfl : ([Value.nat q,Value.nil] : List Value)[1]?=some .nil)))
      (Eval.lit (p := p) [.nat q,.nil] 1)
    simpa [trialsBody,Sampling.trialsC,boolVal,listVal] using h
  | cons d ds ih =>
    obtain ⟨tt,et,ht⟩ := ih (fun a ha => hx a (by simp [ha]))
    have args : Evals p [.nat q,listVal ((d::ds).map Value.nat)]
        [.var 0,.snd (.var 1)] [.nat q,listVal (ds.map Value.nat)] 7 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
    have tailRun := Eval.call args hc et
    have headRun : Eval p [boolVal (Sampling.trialsC q ds).1,.nat q,listVal ((d::ds).map Value.nat)]
        (.fst (.var 2)) (.nat d) 4 := Eval.fst (Eval.var rfl)
    obtain ⟨ta,ea,ha⟩ := trialsAfter_execution p q d M (Sampling.trialsC q ds).1 (d::ds) hq (hx d (by simp))
    have outer : Eval p [.nat q,listVal ((d::ds).map Value.nat)] (.isnil (.var 1)) (.nat 0) 3 :=
      Eval.isnil_pair (Eval.var rfl)
    have result := Eval.ite_zero (yes := Expr.lit 1) outer (Eval.letE tailRun (Eval.letE headRun ea))
    refine ⟨tt+p.length+18+ta,?_,?_⟩
    · convert result using 1 <;> (try simp only [trialsBody,Sampling.trialsC]) <;> ring
    · simp only [List.length_cons] at *
      unfold trialsFactor15 at *
      nlinarith

theorem trials_source_overhead (p : Program) (hc : lookup p 110=some trialsBody)
    (q M : Nat) (xs : List Nat) (hq : q≤M) (hx : ∀ d∈xs,d≤M) :
    ∃ t, Eval p [.nat q,listVal (xs.map Value.nat)] trialsBody (boolVal (Sampling.trialsC q xs).1) t ∧
      t≤trialsFactor15 p M*(Sampling.trialsC q xs).2 := by
  obtain ⟨t,et,ht⟩ := trials_body_execution p hc q M xs hq hx
  rw [Sampling.trialsC_cost]
  exact ⟨t,et,ht.trans (by nlinarith)⟩

theorem trialPrime_finish_execution (p : Program) (q : Nat) (b : Bool) (xs : List Nat) :
    ∃ t, Eval p [boolVal b,listVal (xs.map Value.nat),.nat q]
      (.ite (.bin .le (.lit 2) (.var 2)) (.var 0) (.lit 0))
      (boolVal (decide (2≤q) && b)) t ∧ t≤9+scalarCost .le 2 q := by
  have hs : (2 : Nat).size=2 := by simpa using Nat.size_pow (n := 1)
  have cond : Eval p [boolVal b,listVal (xs.map Value.nat),.nat q]
      (.bin .le (.lit 2) (.var 2)) (.nat (if 2≤q then 1 else 0)) (6+scalarCost .le 2 q) := by
    convert Eval.bin BinOp.le (Eval.lit (p := p) [boolVal b,listVal (xs.map Value.nat),.nat q] 2)
      (Eval.var (p := p) (rfl : ([boolVal b,listVal (xs.map Value.nat),Value.nat q] : List Value)[2]?=some (.nat q))) using 1 <;>
      simp [evalOp,hs]
  by_cases h : 2≤q
  · have hv : Eval p [boolVal b,listVal (xs.map Value.nat),.nat q] (.var 0) (boolVal b) 1 := Eval.var rfl
    have r := Eval.ite_pos (no := Expr.lit 0) (by decide : (1 : Nat)≠0)
      (by simpa only [if_pos h] using cond) hv
    refine ⟨9+scalarCost .le 2 q,?_,by omega⟩
    convert r using 1 <;> simp [h,Nat.size_one] <;> omega
  · have r := Eval.ite_zero (yes := Expr.var 0) (by simpa only [if_neg h] using cond)
      (Eval.lit (p := p) [boolVal b,listVal (xs.map Value.nat),.nat q] 0)
    refine ⟨8+scalarCost .le 2 q,?_,by omega⟩
    convert r using 1 <;> simp [h,boolVal] <;> omega

def trialPrimeBudget15 (p : Program) (q : Nat) : Nat :=
  (q+1)^2*(3*p.length+50+2*scalarCeiling q)+
    (q+1)*trialsFactor15 p q+2*p.length+scalarCeiling (q+2)+30

theorem trialPrime_body_execution (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (ht : lookup p 110=some trialsBody) (q : Nat) :
    ∃ t, Eval p [.nat q] trialPrimeBody (boolVal (Sampling.trialPrimeC q).1) t ∧
      t≤trialPrimeBudget15 p q := by
  have args : Evals p [.nat q] [.var 0] [.nat q] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have rangeCall := Eval.call args hr (range_body_execution p ha hr q)
  obtain ⟨tt,et,hb⟩ := trials_body_execution p ht q q (List.range q) (by omega)
    (by intro d hd; exact Nat.le_of_lt (List.mem_range.mp hd))
  have ta : Evals p [listVal ((List.range q).map Value.nat),.nat q]
      [.var 1,.var 0] [.nat q,listVal ((List.range q).map Value.nat)] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have trialCall := Eval.call ta ht et
  obtain ⟨tf,ef,hf⟩ := trialPrime_finish_execution p q (Sampling.trialsC q (List.range q)).1 (List.range q)
  have result := Eval.letE rangeCall (Eval.letE trialCall ef)
  refine ⟨3+rangeTime p q+p.length+1+(6+tt+p.length+1+tf+1)+1,?_,?_⟩
  · simpa only [trialPrimeBody,Sampling.trialPrimeC] using result
  · have hR := rangeTime_bound p q
    have hle : scalarCost .le 2 q≤scalarCeiling (q+2) := by
      apply scalarCost_bound .le 2 q (q+4) (by omega) (by omega)
      simp only [evalOp]; split <;> omega
    simp only [List.length_range] at hb
    unfold trialPrimeBudget15
    omega

theorem trialPrime_operational_spec (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (ht : lookup p 110=some trialsBody) (q : Nat) :
    ∃ t b, Eval p [.nat q] trialPrimeBody (boolVal b) t ∧
      (b=true ↔ Nat.Prime q) ∧ t≤trialPrimeBudget15 p q := by
  obtain ⟨t,et,hb⟩ := trialPrime_body_execution p ha hr ht q
  exact ⟨t,(Sampling.trialPrimeC q).1,et,Sampling.trialPrimeC_spec q,hb⟩

def findPrimeTail : Expr := .call 112 [.var 2,.snd (.var 3)]
def findPrimeAfter : Expr :=
  .ite (.bin .le (.var 2) (.var 1))
    (.ite (.var 0) (.pair (.var 1) .nil) findPrimeTail) findPrimeTail
def findPrimeBody : Expr :=
  .ite (.isnil (.var 1)) .nil
    (.letE (.fst (.var 1)) (.letE (.call 111 [.var 0]) findPrimeAfter))

theorem trialPrimeBudget_mono (p : Program) (q M : Nat) (h : q≤M) :
    trialPrimeBudget15 p q≤trialPrimeBudget15 p M := by
  have hs := scalarCeiling_mono q M h
  have hs2 := scalarCeiling_mono (q+2) (M+2) (by omega)
  have htf : trialsFactor15 p q≤trialsFactor15 p M := by unfold trialsFactor15; omega
  have hR := Nat.mul_le_mul (Nat.pow_le_pow_left (show q+1≤M+1 by omega) 2)
    (show 3*p.length+50+2*scalarCeiling q≤3*p.length+50+2*scalarCeiling M by omega)
  have hT := Nat.mul_le_mul (show q+1≤M+1 by omega) htf
  unfold trialPrimeBudget15
  omega

theorem findPrime_after_execution (p : Program) (measure q : Nat) (b : Bool) (qs : List Nat)
    (answer : Option Nat) (tailTime : Nat)
    (tailRun : Eval p [boolVal b,.nat q,.nat measure,listVal ((q::qs).map Value.nat)]
      findPrimeTail (optionNatVal answer) tailTime) :
    ∃ t, Eval p [boolVal b,.nat q,.nat measure,listVal ((q::qs).map Value.nat)] findPrimeAfter
      (optionNatVal (if measure≤q ∧ b=true then some q else answer)) t ∧
      t≤tailTime+15+scalarCost .le measure q := by
  let env := [boolVal b,Value.nat q,.nat measure,listVal ((q::qs).map Value.nat)]
  have cond : Eval p env (.bin .le (.var 2) (.var 1)) (.nat (if measure≤q then 1 else 0))
      (5+scalarCost .le measure q) := by
    convert Eval.bin BinOp.le (Eval.var (p := p) (rfl : env[2]?=some (.nat measure)))
      (Eval.var (p := p) (rfl : env[1]?=some (.nat q))) using 1 <;> simp [evalOp]
  by_cases h : measure≤q
  · cases b with
    | true =>
      have hv : Eval p env (.var 0) (.nat 1) 1 := Eval.var rfl
      have yes : Eval p env (.pair (.var 1) .nil) (.pair (.nat q) .nil) 4 :=
        Eval.pair (Eval.var rfl) (Eval.nil _)
      have r := Eval.ite_pos (no := findPrimeTail) (by decide : (1 : Nat)≠0)
        (by simpa only [if_pos h] using cond)
        (Eval.ite_pos (no := findPrimeTail) (by decide : (1 : Nat)≠0) hv yes)
      refine ⟨14+scalarCost .le measure q,?_,by omega⟩
      convert r using 1 <;> (try simp [findPrimeAfter,optionNatVal,h,Nat.size_one]) <;> omega
    | false =>
      have hv : Eval p env (.var 0) (.nat 0) 1 := Eval.var rfl
      have r := Eval.ite_pos (no := findPrimeTail) (by decide : (1 : Nat)≠0)
        (by simpa only [if_pos h] using cond)
        (Eval.ite_zero (yes := Expr.pair (.var 1) .nil) hv tailRun)
      refine ⟨tailTime+9+scalarCost .le measure q,?_,by omega⟩
      convert r using 1 <;> (try simp [findPrimeAfter,h,Nat.size_one]) <;> omega
  · have r := Eval.ite_zero (yes := Expr.ite (.var 0) (.pair (.var 1) .nil) findPrimeTail)
      (by simpa only [if_neg h] using cond) tailRun
    refine ⟨tailTime+6+scalarCost .le measure q,?_,by omega⟩
    convert r using 1 <;> (try simp [findPrimeAfter,h]) <;> omega

def findPrimeFactor15 (p : Program) (measure M : Nat) : Nat :=
  trialPrimeBudget15 p M+2*p.length+100+scalarCeiling (measure+M+3)

theorem findPrime_body_execution (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (ht : lookup p 110=some trialsBody) (hp : lookup p 111=some trialPrimeBody)
    (hf : lookup p 112=some findPrimeBody)
    (measure M : Nat) (xs : List Nat) (hx : ∀ q∈xs,q≤M) :
    ∃ t, Eval p [.nat measure,listVal (xs.map Value.nat)] findPrimeBody
      (optionNatVal (Sampling.findPrimeC measure xs).1) t ∧
      t≤(xs.length+1)*findPrimeFactor15 p measure M := by
  induction xs with
  | nil =>
    refine ⟨6,?_,?_⟩
    · have r := Eval.ite_pos
        (no := Expr.letE (.fst (.var 1)) (.letE (.call 111 [.var 0]) findPrimeAfter))
        (by decide : (1 : Nat)≠0)
        (Eval.isnil_nil (Eval.var (p := p) (rfl : ([Value.nat measure,Value.nil] : List Value)[1]?=some .nil)))
        (Eval.nil (p := p) [.nat measure,.nil])
      simpa [findPrimeBody,Sampling.findPrimeC,optionNatVal,listVal] using r
    · simp only [List.length_nil,Nat.zero_add,Nat.one_mul]
      unfold findPrimeFactor15; omega
  | cons q qs ih =>
    have hq := hx q (by simp)
    obtain ⟨tr,er,hbr⟩ := ih (fun a ha => hx a (by simp [ha]))
    obtain ⟨tp,ep,hbp⟩ := trialPrime_body_execution p ha hr ht q
    have pArgs : Evals p [.nat q,.nat measure,listVal ((q::qs).map Value.nat)] [.var 0] [.nat q] 3 :=
      Evals.cons (Eval.var rfl) (Evals.nil _)
    have pRun := Eval.call pArgs hp ep
    have recArgs : Evals p [boolVal (Sampling.trialPrimeC q).1,.nat q,.nat measure,listVal ((q::qs).map Value.nat)]
        [.var 2,.snd (.var 3)] [.nat measure,listVal (qs.map Value.nat)] 11 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
    have recRun := Eval.call recArgs hf er
    obtain ⟨ta,ea,hba⟩ := findPrime_after_execution p measure q (Sampling.trialPrimeC q).1 qs
      (Sampling.findPrimeC measure qs).1 _ recRun
    have head : Eval p [.nat measure,listVal ((q::qs).map Value.nat)] (.fst (.var 1)) (.nat q) 3 :=
      Eval.fst (Eval.var rfl)
    have outer : Eval p [.nat measure,listVal ((q::qs).map Value.nat)] (.isnil (.var 1)) (.nat 0) 3 :=
      Eval.isnil_pair (Eval.var rfl)
    have result := Eval.ite_zero (yes := Expr.nil) outer (Eval.letE head (Eval.letE pRun ea))
    refine ⟨tp+p.length+13+ta,?_,?_⟩
    · convert result using 1 <;> (try simp only [findPrimeBody,Sampling.findPrimeC]) <;>
        first | rfl | (split <;> rfl) | ring
    · have hbp' := hbp.trans (trialPrimeBudget_mono p q M hq)
      have hsc : scalarCost .le measure q≤scalarCeiling (measure+M+3) := by
        apply scalarCost_bound .le measure q (measure+M+5) (by omega) (by omega)
        simp only [evalOp]; split <;> omega
      simp only [List.length_cons] at *
      unfold findPrimeFactor15 at *
      nlinarith

def maxOneExpr : Expr := .ite (.bin .le (.lit 1) (.var 0)) (.var 0) (.lit 1)
def doublePlusOneExpr : Expr := .bin .add (.bin .mul (.lit 2) (.var 0)) (.lit 1)
def optionTwoExpr : Expr := .ite (.isnil (.var 0)) (.lit 2) (.fst (.var 0))
def certifiedModuliBody : Expr :=
  .letE maxOneExpr (.letE (.call rangeLabel [doublePlusOneExpr])
    (.letE (.call 112 [.var 1,.var 0]) (.bin .sub optionTwoExpr (.lit 1))))

theorem maxOne_execution (p : Program) (measure : Nat) :
    Eval p [.nat measure] maxOneExpr (.nat (max measure 1)) (6+scalarCost .le 1 measure) := by
  have c : Eval p [.nat measure] (.bin .le (.lit 1) (.var 0))
      (.nat (if 1≤measure then 1 else 0)) (3+scalarCost .le 1 measure) := by
    convert Eval.bin BinOp.le (Eval.lit (p := p) [.nat measure] 1)
      (Eval.var (p := p) (rfl : ([Value.nat measure] : List Value)[0]?=some (.nat measure))) using 1 <;> simp [evalOp]
  by_cases h : 1≤measure
  · have r := Eval.ite_pos (no := Expr.lit 1) (by decide : (1 : Nat)≠0)
      (by simpa only [if_pos h] using c)
      (Eval.var (p := p) (rfl : ([Value.nat measure] : List Value)[0]?=some (.nat measure)))
    convert r using 1 <;> (try simp [maxOneExpr,max_eq_left h,Nat.size_one]) <;> omega
  · have r := Eval.ite_zero (yes := Expr.var 0) (by simpa only [if_neg h] using c)
      (Eval.lit (p := p) [.nat measure] 1)
    convert r using 1 <;> (try simp [maxOneExpr,max_eq_right (by omega : measure≤1)]) <;> omega

theorem doublePlusOne_execution (p : Program) (m measure : Nat) :
    Eval p [.nat m,.nat measure] doublePlusOneExpr (.nat (2*m+1))
      (6+scalarCost .mul 2 m+scalarCost .add (2*m) 1) := by
  have hs : (2 : Nat).size=2 := by simpa using Nat.size_pow (n := 1)
  have mul := Eval.bin BinOp.mul (Eval.lit (p := p) [.nat m,.nat measure] 2)
    (Eval.var (p := p) (rfl : ([Value.nat m,.nat measure] : List Value)[0]?=some (.nat m)))
  convert Eval.bin BinOp.add mul (Eval.lit [.nat m,.nat measure] 1) using 1 <;>
    (try simp only [doublePlusOneExpr,evalOp,hs,Nat.size_one]) <;> omega

theorem optionTwo_execution (p : Program) (answer : Option Nat) (rest : List Value) :
    ∃ t, Eval p (optionNatVal answer::rest) optionTwoExpr (.nat (answer.getD 2)) t ∧ t≤7 := by
  cases answer with
  | none =>
    have hs : (2 : Nat).size=2 := by simpa using Nat.size_pow (n := 1)
    have hv : Eval p (optionNatVal none::rest) (.var 0) .nil 1 := Eval.var rfl
    have r := Eval.ite_pos (no := Expr.fst (.var 0)) (by decide : (1 : Nat)≠0)
      (Eval.isnil_nil hv) (Eval.lit (p := p) (optionNatVal none::rest) 2)
    refine ⟨7,?_,by omega⟩
    simpa only [optionTwoExpr,hs,Nat.size_one] using r
  | some q =>
    have hv : Eval p (optionNatVal (some q)::rest) (.var 0) (.pair (.nat q) .nil) 1 := Eval.var rfl
    exact ⟨5,Eval.ite_zero (Eval.isnil_pair hv) (Eval.fst hv),by omega⟩

def certifiedBudget15 (p : Program) (measure : Nat) : Nat :=
  let m := max measure 1
  (2*m+2)^2*(3*p.length+50+2*scalarCeiling (2*m+1))+
    (2*m+2)*findPrimeFactor15 p m (2*m)+2*p.length+
    4*scalarCeiling (4*m+measure+5)+40

theorem certifiedModuli_body_execution (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (ht : lookup p 110=some trialsBody) (hp : lookup p 111=some trialPrimeBody)
    (hf : lookup p 112=some findPrimeBody) (measure : Nat) :
    ∃ t, Eval p [.nat measure] certifiedModuliBody (.nat (Sampling.certifiedModuliC measure).1) t ∧
      t≤certifiedBudget15 p measure := by
  let m := max measure 1
  have mpos : 0<m := by dsimp [m]; omega
  have ed := doublePlusOne_execution p m measure
  have rangeArgs := Evals.cons ed (Evals.nil [.nat m,.nat measure])
  have rangeCall := Eval.call rangeArgs hr (range_body_execution p ha hr (2*m+1))
  obtain ⟨tf,ef,hbf⟩ := findPrime_body_execution p ha hr ht hp hf m (2*m) (List.range (2*m+1))
    (by intro q hq; have hh := List.mem_range.mp hq; omega)
  have findArgs : Evals p [listVal ((List.range (2*m+1)).map Value.nat),.nat m,.nat measure]
      [.var 1,.var 0] [.nat m,listVal ((List.range (2*m+1)).map Value.nat)] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have findCall := Eval.call findArgs hf ef
  obtain ⟨tout,eo,hbo⟩ := optionTwo_execution p (Sampling.findPrimeC m (List.range (2*m+1))).1
    [listVal ((List.range (2*m+1)).map Value.nat),.nat m,.nat measure]
  have subtract := Eval.bin BinOp.sub eo (Eval.lit
    [optionNatVal (Sampling.findPrimeC m (List.range (2*m+1))).1,
      listVal ((List.range (2*m+1)).map Value.nat),.nat m,.nat measure] 1)
  have result := Eval.letE (maxOne_execution p measure) (Eval.letE rangeCall (Eval.letE findCall subtract))
  let time := 6+scalarCost .le 1 measure+
    (6+scalarCost .mul 2 m+scalarCost .add (2*m) 1+1+1+rangeTime p (2*m+1)+p.length+1+
      (6+tf+p.length+1+(tout+(1 : Nat).size+1+scalarCost .sub (Sampling.primeSearch m) 1)+1)+1)+1
  refine ⟨time,?_,?_⟩
  · simpa only [time,certifiedModuliBody,Sampling.certifiedModuliC,D2.rangeC_value,
      Sampling.primeSearch,evalOp,m] using result
  · have ps := Sampling.primeSearch_spec m mpos
    have h1 : scalarCost .le 1 measure≤scalarCeiling (4*m+measure+5) := by
      apply scalarCost_bound .le 1 measure (4*m+measure+7) (by omega) (by omega)
      simp only [evalOp]; split <;> omega
    have h2 : scalarCost .mul 2 m≤scalarCeiling (4*m+measure+5) := by
      apply scalarCost_bound .mul 2 m (4*m+measure+7) (by omega) (by omega)
      simp only [evalOp]; omega
    have h3 : scalarCost .add (2*m) 1≤scalarCeiling (4*m+measure+5) := by
      apply scalarCost_bound .add (2*m) 1 (4*m+measure+7) (by omega) (by omega)
      simp only [evalOp]; omega
    have h4 : scalarCost .sub (Sampling.primeSearch m) 1≤scalarCeiling (4*m+measure+5) := by
      apply scalarCost_bound .sub (Sampling.primeSearch m) 1 (4*m+measure+7) (by omega) (by omega)
      simp only [evalOp]; omega
    have hR := rangeTime_bound p (2*m+1)
    have hR' : rangeTime p (2*m+1)≤(2*m+2)^2*(3*p.length+50+2*scalarCeiling (2*m+1)) := by
      convert hR using 1 <;> ring
    simp only [List.length_range] at hbf
    have hbf' : tf≤(2*m+2)*findPrimeFactor15 p m (2*m) := by
      convert hbf using 1 <;> ring
    unfold certifiedBudget15
    change time≤_
    dsimp only [time]
    rw [Nat.size_one]
    change _≤(2*m+2)^2*(3*p.length+50+2*scalarCeiling (2*m+1))+
      (2*m+2)*findPrimeFactor15 p m (2*m)+2*p.length+4*scalarCeiling (4*m+measure+5)+40
    omega

theorem certifiedModuli_operational_spec (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (ht : lookup p 110=some trialsBody) (hp : lookup p 111=some trialPrimeBody)
    (hf : lookup p 112=some findPrimeBody) (measure : Nat) :
    ∃ t modulus, Eval p [.nat measure] certifiedModuliBody (.nat modulus) t ∧
      Nat.Prime (1+modulus) ∧ Sampling.PrimeModulus (1+modulus) ∧
      max measure 1≤1+modulus ∧ 1+modulus≤2*max measure 1 ∧ t≤certifiedBudget15 p measure := by
  obtain ⟨t,et,hb⟩ := certifiedModuli_body_execution p ha hr ht hp hf measure
  have hs := Sampling.primeSearch_spec (max measure 1) (by omega)
  have he : 1+(Sampling.certifiedModuliC measure).1=Sampling.primeSearch (max measure 1) := by
    rw [Sampling.certifiedModuliC_value]
    unfold Sampling.certifiedModuli
    have hp2 := hs.1.two_le
    omega
  refine ⟨t,(Sampling.certifiedModuliC measure).1,et,?_,?_,?_,?_,hb⟩
  · simpa only [he] using hs.1
  · rw [he]; exact Sampling.natPrime_to_PrimeModulus hs.1
  · simpa only [he] using hs.2.1
  · simpa only [he] using hs.2.2

theorem certifiedBudget_polynomial (p : Program) (measure : Nat) :
    certifiedBudget15 p measure≤1000000*(p.length+1)*(measure+10)^12 := by
  by_cases hm : 1≤measure
  · simp only [certifiedBudget15,max_eq_left hm]
    unfold findPrimeFactor15 trialPrimeBudget15 trialsFactor15 scalarCeiling
    ring_nf
    omega
  · have hz : measure=0 := by omega
    subst measure
    norm_num [certifiedBudget15,findPrimeFactor15,trialPrimeBudget15,trialsFactor15,scalarCeiling]
    omega

theorem certifiedModuli_source_overhead (p : Program)
    (ha : lookup p appendLabel=some appendBody) (hr : lookup p rangeLabel=some rangeBody)
    (ht : lookup p 110=some trialsBody) (hp : lookup p 111=some trialPrimeBody)
    (hf : lookup p 112=some findPrimeBody) (measure : Nat) :
    ∃ t, Eval p [.nat measure] certifiedModuliBody (.nat (Sampling.certifiedModuliC measure).1) t ∧
      t≤1000000*(p.length+1)*(measure+10)^12*(Sampling.certifiedModuliC measure).2 := by
  obtain ⟨t,et,hb⟩ := certifiedModuli_body_execution p ha hr ht hp hf measure
  have pos : 1≤(Sampling.certifiedModuliC measure).2 := by dsimp only [Sampling.certifiedModuliC]; omega
  exact ⟨t,et,(hb.trans (certifiedBudget_polynomial p measure)).trans (Nat.le_mul_of_pos_right _ pos)⟩

end SmallDiameterColoring.SIM14.Parameters
