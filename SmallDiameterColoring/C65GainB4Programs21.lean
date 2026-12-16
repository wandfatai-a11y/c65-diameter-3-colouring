import SmallDiameterColoring.C65GainPreliminaryBranches21
import SmallDiameterColoring.C65GainReconstruction21
import SmallDiameterColoring.C65GeometryExact20

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Control21 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open GeometryRAM20 Ordinary20 Solver18
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def colorPairValue21 (st : Color×Color) : Value := pairVal (st.1.val,st.2.val)
def allColorPairs21 : List (Color×Color) :=
  (List.finRange 3).flatMap (fun a=>(List.finRange 3).map (a,·))
def colorPairsExpr21 (xs : List (Color×Color)) : Expr :=
  exprList (xs.map (fun st=>Expr.pair (.lit st.1.val) (.lit st.2.val)))

def unequalPairHead21 : Expr := .letE (.call 9621 [.lit 0,.lit 0,.fst (.var 0),.var 1])
  (negateBody20 (.bin .eq (.snd (.var 1)) (.var 0)))
def unequalPairFilter21 : Expr := filterLoopBody 15002 15001
def unequalPairsBody21 : Expr := .call 15002 [colorPairsExpr21 allColorPairs21,.var 0]

def b4Context21 {n : Nat} (s : Flat19 n) (x y : Fin n) : Value :=
  listVal [.nat n,stateVal s.domains,pairsVal s.tables,.nat x.val,.nat y.val]

def b4TwoPairBody21 : Expr := .letE (.call 9652 [contextField 0,contextField 1,contextField 2,
  contextField 3,contextField 4,.fst (.var 0),.snd (.var 0)])
  (.call 14000 [.var 0,.fst (.var 2)])
def b4TwoMapBody21 : Expr := mapLoopBody 15005 15004

-- The only guard is x=y. Adjacent pairs and rejected merge states are retained.
def b4MergeTrialBody21 : Expr := .ite (.bin .eq (.var 3) (.var 4)) .nil
  (.letE (.bin .sub (.var 0) (.lit 1))
    (.letE (.call 9642 [.var 0,.var 4,.var 5,.var 6,.var 2,.var 3])
      (.pair (.pair (exprList [.var 1,.fst (.var 0),.snd (.var 0)])
        (exprList [.lit 1,.var 5,.var 6,.var 2,.var 7])) .nil)))

def b4PreliminaryBody21 : Expr := .letE (.call 15000 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5])
  (.letE (.call 15003 [.var 6])
    (.letE (.call 15005 [.var 0,exprList [.var 2,.var 3,.var 4,.var 5,.var 6]])
      (.call 100 [.var 2,.var 0])))

def b4Entries21 : Program := [(15000,b4MergeTrialBody21),(15001,unequalPairHead21),
  (15002,unequalPairFilter21),(15003,unequalPairsBody21),(15004,b4TwoPairBody21),
  (15005,b4TwoMapBody21),(15006,b4PreliminaryBody21)]
def b4Program21 : Program := preliminaryProgram21++b4Entries21

theorem b4_preserves_preliminary21 : PreservesLookup20 preliminaryProgram21 b4Program21 :=
  append_preserves_lookup20 _ _

theorem b4_preserves_merge21 : PreservesLookup20 mergeProgram20 b4Program21 := by
  intro label body found
  have a:=ordinary_quotient_preserves_merge20 label body found
  have b:=append_preserves_lookup20 ordinaryQuotientProgram20 gainB1Extra20 label body a
  exact b4_preserves_preliminary21 label body (preliminary_preserves_b1_21 label body b)

theorem b4_preserves_two_child21 : PreservesLookup20 gainOtherChildrenProgram20 b4Program21 := by
  intro label body found
  have a:=append_preserves_lookup20 gainOtherChildrenProgram20 gainChooseExtra20 label body found
  have b:=append_preserves_lookup20 gainChooseProgram20 (dest3Program20++pathTargetsEntries21++preliminaryEntries21++b4Entries21) label body a
  simpa only [b4Program21,preliminaryProgram21,pathTargetsProgram21,List.append_assoc] using b

theorem unequal_pairs_filter_source21 (h : Palette) :
    allColorPairs21.filter (fun st=>decide (st.2≠h st.1))=unequalColorPairs18 h := by
  simp only [allColorPairs21,unequalColorPairs18,List.filter_flatMap,List.filter_map]
  rfl

theorem unequal_pairs_length21 (h : Palette) : (unequalColorPairs18 h).length=6 := by
  have all:=palettes_complete18 h
  change h∈[Equiv.refl _,Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2),(Equiv.swap 1 2).trans (Equiv.swap 0 1)] at all
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at all
  rcases all with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end SmallDiameterColoring.D3C65.Gain.Physical21
