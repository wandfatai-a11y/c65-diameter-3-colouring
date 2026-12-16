import SmallDiameterColoring.C65GainClassRelation21
import SmallDiameterColoring.C65OrdinaryControlLink20

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

-- Every test queries the complete forbidden table. Three-word palettes are data.
def commonClassBody21 : Expr :=
  .letE (.call 9603 [.var 0,.var 2,.var 4])
    (.letE (.call 9603 [.var 2,.var 3,.var 5])
      (.letE (.call 9607 [.var 2,.var 4,.var 6])
        (.letE (.call 9607 [.var 4,.var 5,.var 7])
          (.letE (.call 11020 [.var 1,.var 0,.var 7])
            (andExpr (andExpr (.var 4) (.var 3)) (.var 0))))))

def classContext21 {n : Nat} (s : Flat19 n) (x y : Fin n) (h : Palette) : Value :=
  listVal [pairsVal s.tables,.nat x.val,.nat y.val,tripleValue20 (tripleOf20 h)]

def commonClassHead21 : Expr := .call 11021 [contextField 1,contextField 2,.var 0,contextField 3,contextField 0]
def commonClassFilter21 : Expr := filterLoopBody 11023 11022
def commonClassEnumeration21 : Expr := .letE (.call 101 [.var 0])
  (.call 11023 [.var 0,exprList [.var 2,.var 3,.var 4,.var 5]])

def targetAdjContext21 {n : Nat} (s : Flat19 n) (w : Fin n) : Value :=
  listVal [pairsVal s.tables,.nat w.val]

def targetAdjHead21 : Expr := .call 9603 [.var 0,contextField 1,contextField 0]
def targetAdjFilter21 : Expr := filterLoopBody 11026 11025

def classTargetContext21 {n : Nat} (s : Flat19 n) (xs : List (Fin n)) : Value :=
  listVal [stateVal s.domains,pairsVal s.tables,natsVal (xs.map Fin.val)]

def classTargetHead21 : Expr := .letE (.call 20 [contextField 0,.var 0])
  (.letE (.call 11026 [.fst (.snd (.snd (.var 2))),
    exprList [.fst (.snd (.var 2)),.var 1]])
    (andExpr (.var 1) (.ite (.isnil (.var 0)) (.lit 0) (.lit 1))))

def classTargetsFilter21 : Expr := filterLoopBody 11028 11027
def classTargetsBody21 : Expr := .letE (.call 11024 [.var 0,.var 2,.var 3,.var 4,.var 5])
  (.letE (.call 101 [.var 1]) (.call 11028 [.var 0,exprList [.var 3,.var 4,.var 1]]))

def classTargetsEntries21 : Program := [(11020,classRelationBody21),(11021,commonClassBody21),
  (11022,commonClassHead21),(11023,commonClassFilter21),(11024,commonClassEnumeration21),
  (11025,targetAdjHead21),(11026,targetAdjFilter21),(11027,classTargetHead21),
  (11028,classTargetsFilter21),(11029,classTargetsBody21)]

def classTargetsProgram21 : Program := gainChooseProgram20++classTargetsEntries21

theorem class_preserves_support21 : PreservesLookup20 supportProgram20 classTargetsProgram21 := by
  apply OrdinaryControl20.preserve_of_keys20
  intro label key
  change label∈[0,3,9000,9001,9002,9003,9004,9005,7,8,9,100,101,4,9006,9007,9008,9600,9601,9602,9603] at key
  fin_cases key <;> rfl

theorem class_preserves_preferred21 : PreservesLookup20 gainSupportProgram20 classTargetsProgram21 := by
  apply OrdinaryControl20.preserve_of_keys20
  intro label key
  change label∈[0,3,9000,9001,9002,9003,9004,9005,7,8,9,100,101,4,9006,9007,9008,9600,9601,9602,9603,9604,9605,9606,9607] at key
  fin_cases key <;> rfl

def classAdjFee21 (P : Program) (n T : Nat) : Nat :=
  (P.length+1)*100001000*(n+3)^3*(T+1)
def classPreferredFee21 (P : Program) (n T : Nat) : Nat :=
  (P.length+1)*3000000000*(n+3)^3*(T+1)
def commonClassFee21 (P : Program) (n T : Nat) : Nat :=
  2*classAdjFee21 P n T+2*classPreferredFee21 P n T+classRelationFee21 P+5*P.length+500

theorem class_adj_execution21 {n : Nat} (s : Flat19 n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (u v : Fin n) :
    BoundedRun classTargetsProgram21 [.nat u.val,.nat v.val,pairsVal s.tables] adjacencyBody20
      (boolVal (strongAdjacency20 s u v)) (classAdjFee21 classTargetsProgram21 n s.tables.length) := by
  obtain ⟨t,ev,paid⟩:=strong_adjacency_execution20 s bound u v
  obtain ⟨t',ev',cost⟩:=eval_transport20 class_preserves_support21 ev
  refine ⟨t',ev',cost.trans ((Nat.mul_le_mul_left _ paid).trans (le_of_eq ?_))⟩
  unfold classAdjFee21
  ring

theorem class_preferred_execution21 {n : Nat} (s : Flat19 n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (u v : Fin n) :
    BoundedRun classTargetsProgram21 [.nat u.val,.nat v.val,pairsVal s.tables] preferredTotalBody20
      (tripleValue20 (tripleOf20 (Phase18.preferred18 (decode19 s) u v)))
      (classPreferredFee21 classTargetsProgram21 n s.tables.length) := by
  obtain ⟨t,ev,paid⟩:=preferred_total_execution20 s bound u v
  obtain ⟨t',ev',cost⟩:=eval_transport20 class_preserves_preferred21 ev
  refine ⟨t',ev',cost.trans ((Nat.mul_le_mul_left _ paid).trans (le_of_eq ?_))⟩
  unfold classPreferredFee21
  ring

end SmallDiameterColoring.D3C65.Gain.Physical21
