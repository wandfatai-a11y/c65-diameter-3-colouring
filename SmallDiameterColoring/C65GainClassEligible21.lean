import SmallDiameterColoring.C65GainClassTargetCosts21
import SmallDiameterColoring.C65OrdinaryB3Scan20
import SmallDiameterColoring.C65GeometryExact20

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open SamplingRAM20 GeometryRAM20 Ordinary20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def classCountBody21 : Expr := .letE (.call 11029 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5])
  (.call 287 [.var 0])

def classEligibleBody21 : Expr := .letE (.call 20 [.var 1,.var 3])
  (.letE (.call 20 [.var 2,.var 5])
    (.letE (.call 11043 [.var 2,.var 3,.var 4,.var 5,.var 6,.var 7])
      (andExpr (andExpr (.var 2) (.var 1))
        (andExpr (negateBody20 (.bin .eq (.var 6) (.var 7))) (.bin .le (.var 9) (.var 0))))))

def classEligibleEntries21 : Program := [(11043,classCountBody21),(11044,classEligibleBody21)]
def classEligibleProgram21 : Program := classTargetsProgram21++classEligibleEntries21

def classCount21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) : Nat :=
  (classTargets (decode19 s) (Phase18.preferred18 (decode19 s)) x y h).card

def classCountFee21 {n : Nat} (s : Flat19 n) : Nat :=
  (classEligibleProgram21.length+1)*classTargetsFee21 s+
    lengthFactor classEligibleProgram21 n*(n+1)+2*classEligibleProgram21.length+100

theorem class_count_execution21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (x y : Fin n) (h : Palette) :
    BoundedRun classEligibleProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]
      classCountBody21 (.nat (classCount21 s x y h)) (classCountFee21 s) := by
  let P:=classEligibleProgram21
  let xs:=classTargetsList21 s x y h
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]
  let env1:=natsVal (xs.map Fin.val)::env0
  obtain ⟨t,ev,paid⟩:=class_targets_execution21 s hl bound x y h
  obtain ⟨tu,eu,pu⟩:=eval_append20 classEligibleEntries21 ev
  have args:Evals P env0 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)] 28 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env0))))))
  have tc:=Eval.call args (show lookup P 11029=some classTargetsBody21 from rfl) eu
  have leRun:=length_body_execution P (show lookup P 287=some lengthBody from rfl)
    ((xs.map Fin.val).map Value.nat)
  simp only [List.length_map] at leRun
  have lePhysical:Eval P [natsVal (xs.map Fin.val)] lengthBody (.nat xs.length) (lengthTime P xs.length) := leRun
  have la:Evals P env1 [.var 0] [natsVal (xs.map Fin.val)] 3 := Evals.cons (Eval.var rfl) (Evals.nil env1)
  have lc:=Eval.call la (show lookup P 287=some lengthBody from rfl) lePhysical
  have size:xs.length≤n:=class_targets_length21 s x y h
  have factor:lengthFactor P xs.length≤lengthFactor P n := by
    unfold lengthFactor
    exact Nat.add_le_add_left (Arithmetic.scalarCeiling_mono _ _ size) _
  have lengthPaid: lengthTime P xs.length≤lengthFactor P n*(n+1) :=
    (lengthTime_bound P xs.length).trans (Nat.mul_le_mul factor (by omega))
  have tariff:=pu.trans (Nat.mul_le_mul_left (P.length+1) paid)
  refine ⟨(28+tu+P.length+1)+(3+lengthTime P xs.length+P.length+1)+1,?_,?_⟩
  · have card:xs.length=classCount21 s x y h:=class_targets_card21 s x y h
    simpa only [classCountBody21,env0,env1,card] using Eval.letE tc lc
  · unfold classCountFee21
    dsimp only [P] at *
    omega

def classEligible21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) (E : Nat) : Prop :=
  Ternary s.domains x ∧ Ternary s.domains y ∧ x≠y ∧ E≤classCount21 s x y h

instance {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) (E : Nat) : Decidable (classEligible21 s x y h E) :=
  inferInstanceAs (Decidable (Ternary s.domains x ∧ Ternary s.domains y ∧ x≠y ∧ E≤classCount21 s x y h))

def classEligibleFee21 {n : Nat} (s : Flat19 n) (E : Nat) : Nat :=
  2*ternaryTime15 classEligibleProgram21 n+classCountFee21 s+
    Arithmetic.scalarCeiling (n+3)+thresholdTariff15 n E+3*classEligibleProgram21.length+300

theorem class_eligible_execution21 {n : Nat} (s : Flat19 n) (hl:s.domains.length≤3*n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (x y : Fin n) (h : Palette) (E : Nat) :
    BoundedRun classEligibleProgram21 [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h),.nat E]
      classEligibleBody21 (boolVal (decide (classEligible21 s x y h E))) (classEligibleFee21 s E) := by
  let P:=classEligibleProgram21
  let tx:=decide (Ternary s.domains x)
  let ty:=decide (Ternary s.domains y)
  let count:=classCount21 s x y h
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h),.nat E]
  let env1:=boolVal tx::env0
  let env2:=boolVal ty::env1
  let env3:=Value.nat count::env2
  obtain ⟨tt,et,pt⟩:=ternary_body_execution15 P rfl rfl s.domains hl x
  obtain ⟨tu,eu,pu⟩:=ternary_body_execution15 P rfl rfl s.domains hl y
  rw [ternaryC_result] at et eu
  obtain ⟨tc,ec,pc⟩:=class_count_execution21 s hl bound x y h
  have argsT:Evals P env0 [.var 1,.var 3] [stateVal s.domains,.nat x.val] 9 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env0))
  have au:Evals P env1 [.var 2,.var 5] [stateVal s.domains,.nat y.val] 12 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1))
  have ac:Evals P env2 [.var 2,.var 3,.var 4,.var 5,.var 6,.var 7]
      [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)] 40 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env2))))))
  have ct:=Eval.call argsT (show lookup P 20=some ternaryBody15 from rfl) et
  have cu:=Eval.call au (show lookup P 20=some ternaryBody15 from rfl) eu
  have cc:=Eval.call ac (show lookup P 11043=some classCountBody21 from rfl) ec
  have equality:BoundedRun P env3 (.bin .eq (.var 6) (.var 7)) (boolVal (decide (x=y)))
      (15+Arithmetic.scalarCeiling (n+3)) := by
    have scalar:=Arithmetic.scalarCost_bound .eq x.val y.val (n+5)
      (by have:=x.isLt;omega) (by have:=y.isLt;omega) (by simp only [evalOp];split <;> omega)
    refine ⟨15+scalarCost .eq x.val y.val,?_,?_⟩
    · simpa only [evalOp,boolVal,decide_eq_true_eq,Fin.val_inj] using
        Eval.bin .eq (Eval.var (p:=P) (env:=env3) (i:=6) rfl) (Eval.var (p:=P) (env:=env3) (i:=7) rfl)
    · change 15+scalarCost .eq x.val y.val≤15+(1+(3*(n+5)+1)^3)
      exact Nat.add_le_add_left scalar 15
  have ne:=negate_eval20 equality
  have negval:Bool.not (decide (x=y))=decide (x≠y) := by simp
  rw [negval] at ne
  have size:count≤n := by
    change classCount21 s x y h≤n
    unfold classCount21
    rw [←class_targets_card21 s x y h]
    exact class_targets_length21 s x y h
  have scalar:=threshold_scalar_bound20 n E count size
  have compare:BoundedRun P env3 (.bin .le (.var 9) (.var 0)) (boolVal (decide (E≤count)))
      (11+thresholdTariff15 n E) := by
    refine ⟨11+scalarCost .le E count,?_,by omega⟩
    simpa only [evalOp,boolVal,decide_eq_true_eq] using
      Eval.bin .le (Eval.var (p:=P) (env:=env3) (i:=9) rfl) (Eval.var (p:=P) (env:=env3) (i:=0) rfl)
  have vx:BoundedRun P env3 (.var 2) (boolVal tx) 3 := ⟨_,Eval.var rfl,le_rfl⟩
  have vy:BoundedRun P env3 (.var 1) (boolVal ty) 2 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨tr,er,pr⟩:=and_eval20 (and_eval20 vx vy) (and_eval20 ne compare)
  have value:Bool.and (Bool.and tx ty) (Bool.and (decide (x≠y)) (decide (E≤count)))=
      decide (classEligible21 s x y h E) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,tx,ty,classEligible21,count]
    tauto
  rw [value] at er
  refine ⟨(9+tt+P.length+1)+((12+tu+P.length+1)+((40+tc+P.length+1)+tr+1)+1)+1,?_,?_⟩
  · simpa only [classEligibleBody21,env0,env1,env2,env3] using Eval.letE ct (Eval.letE cu (Eval.letE cc er))
  · unfold classEligibleFee21
    dsimp only [P] at *
    omega

end SmallDiameterColoring.D3C65.Gain.Physical21
