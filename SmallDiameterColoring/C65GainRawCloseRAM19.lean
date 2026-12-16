import SmallDiameterColoring.C65GainFinderRAM19

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def closeNextBody19 : Expr :=
  .letE (.call 3 [.snd (.fst (.var 0)),.var 2])
    (.call 9003 [.var 2,.var 0,.var 4])
def closeRawBody19 : Expr :=
  .letE (.call 9002 [.var 0,.var 1,.var 2])
    (.ite (.isnil (.var 0)) (.var 2) closeNextBody19)

def loopFee19 (p : Program) (n : Nat) : Nat :=
  finderFee19 p n+eraseFactor p (n+3)+3*p.length+100

-- The canonical candidate list is a physical input to this body. It is shared
-- unchanged by recursive calls. Its construction is certified separately.
theorem closeRaw_execution19 {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (hchecks : lookup p 9001=some eligibleChecks)
    (helig : lookup p 9000=some eligibilityBody19) (hfind : lookup p 9002=some findBody19)
    (herase : lookup p 3=some eraseBody) (hloop : lookup p 9003=some closeRawBody19)
    (s : Flat19 n) (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) :
    BoundedRun p [pairsVal s.tables,stateVal s.domains,quadListVal19 (closureMoves n)] closeRawBody19
      (stateVal (closeRawC19 s).1.domains) (loopFee19 p n*(closeRawC19 s).2) := by
  let env0:=[pairsVal s.tables,stateVal s.domains,quadListVal19 (closureMoves n)]
  obtain ⟨tf,find,findCost⟩:=find_execution19 p h0 hchecks helig hfind s bound (closureMoves n)
  have args : Evals p env0 [.var 0,.var 1,.var 2]
      [pairsVal s.tables,stateVal s.domains,quadListVal19 (closureMoves n)] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have callFind := Eval.call args hfind find
  have findPaid : tf≤loopFee19 p n*(findC19 s (closureMoves n)).2 :=
    findCost.trans (Nat.mul_le_mul_right _ (by unfold loopFee19; omega))
  cases hq : (findC19 s (closureMoves n)).1 with
  | none =>
    simp only [hq,foundVal19] at callFind
    let env1:=Value.nil::env0
    have nilTest : Eval p env1 (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have returned : Eval p env1 (.var 2) (stateVal s.domains) 3 := Eval.var rfl
    have run:=Eval.letE callFind (Eval.ite_pos (no:=closeNextBody19) (by decide) nilTest returned)
    have source : closeRawC19 s=(s,100*(9*n*n+3*n+1)+(findC19 s (closureMoves n)).2) := by
      rw [closeRawC19]
      split
      · rfl
      · rename_i m hm
        exact Option.noConfusion (hq.symm.trans hm)
    rw [source]
    refine ⟨10+tf+p.length+1+(2+3+Nat.size 1+1)+1,?_,?_⟩
    · simpa only [closeRawBody19] using run
    · simp only [Nat.size_one]
      have base := Nat.mul_le_mul_left (loopFee19 p n) (show 1≤100*(9*n*n+3*n+1) by omega)
      simp only [Nat.mul_one] at base
      have fee : 3*p.length+100≤loopFee19 p n := by unfold loopFee19; omega
      simp only [Prod.snd,Nat.mul_add]
      omega
  | some m =>
    have eligible : ClosureEligible (decode19 s) m := findClosureMove_some _ m
      (by simpa only [find_result19,findClosureMove] using hq)
    have dec : (eraseC19 s m.2.2.1 m.2.2.2).1.domains.length<s.domains.length := by
      rw [(erase_result19 s _ _).1]
      exact erase_decreases _ _ _ ((decode_dom19 s _ _).mp eligible.2.1)
    obtain ⟨tr,rec,recCost⟩:=closeRaw_execution19 p h0 hchecks helig hfind herase hloop
      (eraseC19 s m.2.2.1 m.2.2.2).1 (by simpa only [eraseC19] using bound)
    obtain ⟨td,erased,eraseCost⟩:=erase_source_execution p h0 herase s.domains m.2.2.1 m.2.2.2
    simp only [hq,foundVal19] at callFind
    let env1:=Value.pair (quadVal19 m) Value.nil::env0
    let env2:=stateVal (eraseC19 s m.2.2.1 m.2.2.2).1.domains::env1
    have eraseArgs : Evals p env1 [.snd (.fst (.var 0)),.var 2]
        [pairVal (indexPair (m.2.2.1,m.2.2.2)),stateVal s.domains] 9 :=
      Evals.cons (Eval.snd (Eval.fst (Eval.var rfl))) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have callErase : Eval p env1 (.call 3 [.snd (.fst (.var 0)),.var 2])
        (stateVal (eraseC19 s m.2.2.1 m.2.2.2).1.domains) (9+td+p.length+1) :=
      Eval.call eraseArgs herase erased
    have recArgs : Evals p env2 [.var 2,.var 0,.var 4]
        [pairsVal (eraseC19 s m.2.2.1 m.2.2.2).1.tables,
          stateVal (eraseC19 s m.2.2.1 m.2.2.2).1.domains,quadListVal19 (closureMoves n)] 13 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
    have callRec:=Eval.call recArgs hloop rec
    have nonnil : Eval p env1 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have run:=Eval.letE callFind (Eval.ite_zero (yes:=.var 2) nonnil (Eval.letE callErase callRec))
    have source : closeRawC19 s=((closeRawC19 (eraseC19 s m.2.2.1 m.2.2.2).1).1,
        100*(9*n*n+3*n+1)+(findC19 s (closureMoves n)).2+(eraseC19 s m.2.2.1 m.2.2.2).2+4+
          (closeRawC19 (eraseC19 s m.2.2.1 m.2.2.2).1).2) := by
      rw [closeRawC19]
      split
      · rename_i hh; exact Option.noConfusion (hq.symm.trans hh)
      · rename_i t hh
        have eq : t=m:=Option.some.inj (hh.symm.trans hq)
        subst t; rfl
    have erasedPaid : td≤loopFee19 p n*(eraseC19 s m.2.2.1 m.2.2.2).2 := by
      apply eraseCost.trans
      apply Nat.mul_le_mul
      · unfold loopFee19; omega
      · dsimp only [eraseC19]; omega
    rw [source]
    refine ⟨10+tf+p.length+1+(2+((9+td+p.length+1)+(13+tr+p.length+1)+1)+1)+1,?_,?_⟩
    · simpa only [closeRawBody19,closeNextBody19] using run
    · have fee : 3*p.length+100≤loopFee19 p n := by unfold loopFee19; omega
      have base := Nat.mul_le_mul_left (loopFee19 p n) (show 1≤100*(9*n*n+3*n+1) by omega)
      simp only [Nat.mul_one] at base
      simp only [Prod.snd,Nat.mul_add]
      omega
termination_by s.domains.length
decreasing_by
  all_goals
    rw [(erase_result19 _ _ _).1]
    apply erase_decreases
    apply (decode_dom19 _ _ _).mp
    apply (findClosureMove_some _ _ ?_).2.1
    unfold findClosureMove
    rw [←find_result19]
    assumption

end SmallDiameterColoring.D3C65.Gain.Physical19
