import SmallDiameterColoring.C65GainPreferredTotal20
import SmallDiameterColoring.C65GainShadowBounds20
import SmallDiameterColoring.C65GainTerminal17
import SmallDiameterColoring.SATReductionPrograms15
import SmallDiameterColoring.NormalizationProgram14

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.SAT SIM14.Propagation Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem terminal_view_flat20 {n : Nat} (s : Flat19 n) (u : Fin n) :
    TwoSAT.view s.domains u=domainView (decode19 s) u := by
  simp only [domainView,TwoSAT.view,encodedState_sem,decode_dom19]

def clauseFlat20 {n : Nat} (s : Flat19 n) (m : ClosureMove n) : TwoSAT.Clause n :=
  (TwoSAT.avoid (TwoSAT.view s.domains m.1) m.1 m.2.1,
   TwoSAT.avoid (TwoSAT.view s.domains m.2.2.1) m.2.2.1 m.2.2.2)

def reduceFlat20 {n : Nat} (s : Flat19 n) : List (ClosureMove n) → TwoSAT.Formula n
  | [] => []
  | m::ms => if (tableQueryC19 s m.1 m.2.2.1 m.2.1 m.2.2.2).1 then clauseFlat20 s m::reduceFlat20 s ms else reduceFlat20 s ms

theorem clause_flat_source20 {n : Nat} (s : Flat19 n) (m : ClosureMove n) :
    clauseFlat20 s m=clauseOfMove (decode19 s) m := by simp only [clauseFlat20,clauseOfMove,terminal_view_flat20]

theorem reduce_flat_filter20 {n : Nat} (s : Flat19 n) (ms : List (ClosureMove n)) :
    reduceFlat20 s ms=ms.filterMap (fun m => if (m.2.1,m.2.2.2)∈(decode19 s).forbidden m.1 m.2.2.1 then some (clauseOfMove (decode19 s) m) else none) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [reduceFlat20,List.filterMap_cons,clause_flat_source20,ih,tableQueryC19,memC_result,decode_table19,decide_eq_true_eq]
    split <;> rfl

theorem reduce_flat_source20 {n : Nat} (s : Flat19 n) : reduceFlat20 s (closureMoves n)=reduceGain (decode19 s) := by
  rw [reduce_flat_filter20]
  rfl

theorem reduce_flat_length20 {n : Nat} (s : Flat19 n) (ms : List (ClosureMove n)) : (reduceFlat20 s ms).length≤ms.length := by
  rw [reduce_flat_filter20]
  exact List.length_filterMap_le _ _

def terminalData20 {n : Nat} (s : Flat19 n) : Option (TwoSAT.TerminalColorData n) :=
  ((terminalSATC (decode19 s)).1).map (fun a => ⟨s.domains,a⟩)

def materializedTerminal20 {n : Nat} (s : Flat19 n) : Option (List Color) :=
  (terminalData20 s).map (fun a => (Sampling.materializeDataC a).1)

def tableCellBody20 : Expr :=
  .call 0 [.pair
    (keyExpr19 (.fst (.fst (.var 1))) (.snd (.fst (.var 1))))
    (keyExpr19 (.fst (.snd (.var 1))) (.snd (.snd (.var 1)))),.var 0]

def gainClauseBody20 : Expr :=
  .letE (.call 174 [.var 0,.fst (.fst (.var 2))])
    (.letE (.call 175 [.var 0,.fst (.fst (.var 3)),.snd (.fst (.var 3))])
      (.letE (.call 174 [.var 2,.fst (.snd (.var 4))])
        (.letE (.call 175 [.var 0,.fst (.snd (.var 5)),.snd (.snd (.var 5))])
          (.pair (.var 2) (.var 0)))))

def gainReduceScanBody20 : Expr :=
  .ite (.isnil (.var 2)) .nil
    (.letE (.call 9610 [.var 1,.fst (.var 2)])
      (.letE (.call 9612 [.var 1,.var 2,.snd (.var 3)])
        (.ite (.var 1)
          (.letE (.call 9611 [.var 2,.var 3,.fst (.var 4)]) (.pair (.var 0) (.var 1))) (.var 0))))

def gainReduceBody20 : Expr :=
  .letE (.call 9007 [.var 0]) (.call 9612 [.var 2,.var 3,.var 0])

def gainTerminalBody20 : Expr :=
  .letE (.call 9613 [.var 0,.var 1,.var 2])
    (.letE (.call 171 [.var 0,.var 1])
      (.letE (.call 172 [.var 0,.var 2])
        (.ite (.isnil (.var 0)) .nil (.pair (.pair (.var 4) (.fst (.var 0))) .nil))))

def gainMaterializedBody20 : Expr :=
  .letE (.call 9614 [.var 0,.var 1,.var 2])
    (.ite (.isnil (.var 0)) .nil
      (.letE (.call 185 [.fst (.var 0),.var 1]) (.pair (.var 0) .nil)))

def gainTerminalExtra20 : Program :=
  [(10,emptyAtBody),(11,emptyScanBody),(12,rejectBody),
   (9610,tableCellBody20),(9611,gainClauseBody20),(9612,gainReduceScanBody20),(9613,gainReduceBody20),
   (9614,gainTerminalBody20),(9615,gainMaterializedBody20)]

def gainTerminalProgram20 : Program := gainSupportProgram20++reductionProgram15++gainTerminalExtra20

theorem gain_terminal_code20 : ReductionCode15 gainTerminalProgram20 := by
  constructor
  · constructor <;> rfl
  all_goals rfl

end SmallDiameterColoring.D3C65.Gain.Physical20
