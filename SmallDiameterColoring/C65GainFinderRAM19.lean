import SmallDiameterColoring.C65GainEligibilityRAM19

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def quadVal19 {n : Nat} (m : ClosureMove n) : Value :=
  .pair (pairVal (m.1.val,m.2.1.val)) (pairVal (m.2.2.1.val,m.2.2.2.val))
def quadListVal19 {n : Nat} (ms : List (ClosureMove n)) : Value := listVal (ms.map quadVal19)
def foundVal19 {n : Nat} : Option (ClosureMove n) → Value
  | none => .nil
  | some m => .pair (quadVal19 m) .nil

def headArguments19 : List Expr :=
  [.fst (.fst (.fst (.var 2))),.snd (.fst (.fst (.var 2))),
    .fst (.snd (.fst (.var 2))),.snd (.snd (.fst (.var 2))),.var 1,.var 0]

def findBody19 : Expr :=
  .ite (.isnil (.var 2)) .nil
    (.ite (.call 9000 headArguments19) (.pair (.fst (.var 2)) .nil)
      (.call 9002 [.var 0,.var 1,.snd (.var 2)]))

def finderFee19 (p : Program) (n : Nat) : Nat := eligibilityFee19 p (3*n+3)+2*p.length+200

theorem find_execution19 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (hchecks : lookup p 9001=some eligibleChecks) (helig : lookup p 9000=some eligibilityBody19)
    (hfind : lookup p 9002=some findBody19)
    (s : Flat19 n) (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (ms : List (ClosureMove n)) :
    BoundedRun p [pairsVal s.tables,stateVal s.domains,quadListVal19 ms] findBody19
      (foundVal19 (findC19 s ms).1) (finderFee19 p n*(findC19 s ms).2) := by
  induction ms with
  | nil =>
    have test : Eval p [pairsVal s.tables,stateVal s.domains,quadListVal19 (n:=n) []]
        (.isnil (.var 2)) (.nat 1) 4 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨7,?_,?_⟩
    · simpa only [findBody19,findC19,foundVal19,Nat.size_one] using
        Eval.ite_pos (no:=.ite (.call 9000 headArguments19) (.pair (.fst (.var 2)) .nil)
          (.call 9002 [.var 0,.var 1,.snd (.var 2)])) (by decide) test (Eval.nil _)
    · dsimp [findC19,finderFee19,eligibilityFee19]; omega
  | cons m ms ih =>
    let env := [pairsVal s.tables,stateVal s.domains,quadListVal19 (m::ms)]
    obtain ⟨te,eligible,eligibleBound⟩ := eligibility_source_execution19 p h0 hchecks s bound m
    obtain ⟨tr,tail,tailBound⟩ := ih
    have headArgs : Evals p env headArguments19
        [.nat m.1.val,.nat m.2.1.val,.nat m.2.2.1.val,.nat m.2.2.2.val,stateVal s.domains,pairsVal s.tables] 34 := by
      exact Evals.cons (Eval.fst (Eval.fst (Eval.fst (Eval.var (p:=p) (env:=env) (i:=2) rfl))))
        (Evals.cons (Eval.snd (Eval.fst (Eval.fst (Eval.var (p:=p) (env:=env) (i:=2) rfl))))
        (Evals.cons (Eval.fst (Eval.snd (Eval.fst (Eval.var (p:=p) (env:=env) (i:=2) rfl))))
        (Evals.cons (Eval.snd (Eval.snd (Eval.fst (Eval.var (p:=p) (env:=env) (i:=2) rfl))))
        (Evals.cons (Eval.var (p:=p) (env:=env) (i:=1) rfl)
          (Evals.cons (Eval.var (p:=p) (env:=env) (i:=0) rfl) (Evals.nil _))))))
    have test : Eval p env (.call 9000 headArguments19) (boolVal (eligibleC19 s m).1) (34+te+p.length+1) :=
      Eval.call headArgs helig eligible
    have notEmpty : Eval p env (.isnil (.var 2)) (.nat 0) 4 := Eval.isnil_pair (Eval.var rfl)
    cases eq : (eligibleC19 s m).1 with
    | true =>
      have success : Eval p env (.pair (.fst (.var 2)) .nil) (.pair (quadVal19 m) .nil) 6 :=
        Eval.pair (Eval.fst (Eval.var rfl)) (Eval.nil _)
      simp only [eq,boolVal,↓reduceIte] at test
      have run := Eval.ite_zero (yes:=.nil) notEmpty
        (Eval.ite_pos (no:=.call 9002 [.var 0,.var 1,.snd (.var 2)]) (by decide) test success)
      refine ⟨4+(34+te+p.length+1+6+Nat.size 1+1)+1,?_,?_⟩
      · simpa only [findBody19,findC19,eq,↓reduceIte,foundVal19] using run
      · simp only [Nat.size_one,findC19,eq,↓reduceIte]
        change _≤finderFee19 p n*((eligibleC19 s m).2+1)
        unfold finderFee19
        nlinarith
    | false =>
      have tailArgs : Evals p env [.var 0,.var 1,.snd (.var 2)]
          [pairsVal s.tables,stateVal s.domains,quadListVal19 ms] 11 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)))
      have recur := Eval.call tailArgs hfind tail
      simp only [eq,boolVal,Bool.false_eq_true,↓reduceIte] at test
      have run := Eval.ite_zero (yes:=.nil) notEmpty
        (Eval.ite_zero (yes:=.pair (.fst (.var 2)) .nil) test recur)
      refine ⟨4+((34+te+p.length+1)+(11+tr+p.length+1)+1)+1,?_,?_⟩
      · simpa only [findBody19,findC19,eq,Bool.false_eq_true,↓reduceIte] using run
      · simp only [findC19,eq,Bool.false_eq_true,↓reduceIte]
        change _≤finderFee19 p n*((eligibleC19 s m).2+1+(findC19 s ms).2)
        unfold finderFee19 at tailBound ⊢
        nlinarith

end SmallDiameterColoring.D3C65.Gain.Physical19
