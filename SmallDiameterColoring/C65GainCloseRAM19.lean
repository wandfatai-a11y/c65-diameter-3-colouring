import SmallDiameterColoring.C65GainNormalizeRAM19

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

def closeBody19 : Expr :=
  .letE (.call 9004 [.var 0,.var 1]) (.call 9003 [.var 1,.var 0,.var 3])

def closeFee19 (p : Program) (n : Nat) : Nat :=
  normalizeFee19 p n+loopFee19 p n+2*p.length+100

def closureProgram19 : Program :=
  [(0,memPairBody),(3,eraseBody),(9000,eligibilityBody19),(9001,eligibleChecks),
   (9002,findBody19),(9003,closeRawBody19),(9004,normalizeBody19),(9005,closeBody19)]

theorem close_execution19 {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (hchecks : lookup p 9001=some eligibleChecks)
    (helig : lookup p 9000=some eligibilityBody19) (hfind : lookup p 9002=some findBody19)
    (herase : lookup p 3=some eraseBody) (hloop : lookup p 9003=some closeRawBody19)
    (hnorm : lookup p 9004=some normalizeBody19)
    (s : Flat19 n) (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) :
    BoundedRun p [pairsVal s.tables,stateVal s.domains,quadListVal19 (closureMoves n)] closeBody19
      (stateVal (closeC19 s).1.domains) (closeFee19 p n*(closeC19 s).2) := by
  obtain ⟨tn,norm,normCost⟩:=normalize_execution19 p h0 hnorm s bound s.domains
  obtain ⟨tr,raw,rawCost⟩:=closeRaw_execution19 p h0 hchecks helig hfind herase hloop (normalizeC19 s).1
    (by simpa only [normalizeC19] using bound)
  let env0:=[pairsVal s.tables,stateVal s.domains,quadListVal19 (closureMoves n)]
  let env1:=stateVal (normalizeC19 s).1.domains::env0
  have normArgs : Evals p env0 [.var 0,.var 1] [pairsVal s.tables,stateVal s.domains] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have callNorm:=Eval.call normArgs hnorm norm
  have rawArgs : Evals p env1 [.var 1,.var 0,.var 3]
      [pairsVal (normalizeC19 s).1.tables,stateVal (normalizeC19 s).1.domains,quadListVal19 (closureMoves n)] 11 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have callRaw:=Eval.call rawArgs hloop raw
  have run:=Eval.letE callNorm callRaw
  refine ⟨6+tn+p.length+1+(11+tr+p.length+1)+1,?_,?_⟩
  · simpa only [closeBody19,closeC19,normalizeC19] using run
  · have nPaid : tn≤closeFee19 p n*(normalizeC19 s).2 := by
      apply normCost.trans
      apply Nat.mul_le_mul
      · unfold closeFee19; omega
      · dsimp only [normalizeC19]; omega
    have rPaid : tr≤closeFee19 p n*(closeRawC19 (normalizeC19 s).1).2 :=
      rawCost.trans (Nat.mul_le_mul_right _ (by unfold closeFee19;omega))
    have fee : 2*p.length+100≤closeFee19 p n := by unfold closeFee19;omega
    change _≤closeFee19 p n*((normalizeC19 s).2+(closeRawC19 (normalizeC19 s).1).2+4)
    simp only [Nat.mul_add]
    omega

theorem closure_fee_polynomial19 (n : Nat) :
    closeFee19 closureProgram19 n≤1000000*(n+3)^3 := by
  unfold closeFee19 normalizeFee19 loopFee19 finderFee19 eligibilityFee19 eraseFactor memFactor eqBudget
  have plen : closureProgram19.length=8:=rfl
  rw [plen]
  ring_nf
  omega

-- This is the physical-list closure subroutine, with canonical candidates supplied
-- as a physical list. It certifies actual RAM14 Eval, not merely returned values.
theorem closure_RAM_polynomial19 {n : Nat} (s : Flat19 n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3)
    (hl : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n) :
    ∃ticks,Eval closureProgram19 [pairsVal s.tables,stateVal s.domains,quadListVal19 (closureMoves n)]
      closeBody19 (stateVal (closeC19 s).1.domains) ticks ∧ ticks≤100000000000*(n+3)^8 := by
  obtain ⟨t,run,cost⟩:=close_execution19 closureProgram19 rfl rfl rfl rfl rfl rfl rfl s bound
  refine ⟨t,run,?_⟩
  have paid:=Nat.mul_le_mul (closure_fee_polynomial19 n) (close_polynomial19 s hl ht)
  have exactBound : (1000000*(n+3)^3)*(100000*(n+3)^5)=100000000000*(n+3)^8 := by ring
  rw [exactBound] at paid
  exact cost.trans paid

end SmallDiameterColoring.D3C65.Gain.Physical19
