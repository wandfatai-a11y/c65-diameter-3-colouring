import SmallDiameterColoring.C65GainSamplingGrowSource21

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Catalog20
open SamplingCost19 SamplingRAM20 Physical19 Physical20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

-- Same explicit environment layout as the established grow code:
-- [tables, initial domains, current domains, weighted rows, n, fuel].
def growGainDescBody21 : Expr := .letE (.fst (.var 0))
  (.letE (.bin .sub (.var 9) (.lit 1))
    (.letE (.fst (.call 9651 [.var 9,.var 7,.var 5,.fst (.var 1),.snd (.var 1)]))
      (.letE (.fst (.call 9648 [.var 10,.var 8,.var 6,.fst (.var 2),.snd (.var 2)]))
        (.letE (.call 12001 [.var 7,.var 8,.var 1,.var 10,.var 11,.var 2])
          (.letE (.call 12001 [.var 8,.var 9,.var 1,.var 11,.var 12,.var 3]) growResultBody20)))))

def growGainAfterSelect21 : Expr := .ite (.isnil (.var 0)) (.pair (.lit 1) (.var 5)) growGainDescBody21

def growGainAfterFuel21 : Expr := .letE (.call 12000 [.var 6,.var 3,.var 4,.var 2,.var 5]) growGainAfterSelect21

def growGainAfterExit21 : Expr := .ite (.var 0) (.pair (.lit 1) (.var 4))
  (.ite (.bin .eq (.var 7) (.lit 0)) (.pair (.lit 1) (.var 4)) growGainAfterFuel21)

def growGainAfterReject21 : Expr := .ite (.var 0) (.pair (.lit 0) (.var 3))
  (.letE (.call 9480 [.var 2,.var 3,.var 5]) growGainAfterExit21)

def growGainBody21 : Expr := .letE (.call 12 [.var 2,.var 4]) growGainAfterReject21

def growGainEntries21 : Program := [(9480,exitBody20),(12001,growGainBody21)]
def growGainProgram21 : Program := selectGainRowsProgram21++growGainEntries21

structure GrowGainCode21 (P : Program) : Prop where
  select : SelectGainCode21 P
  h10 : lookup P 10=some emptyAtBody
  h11 : lookup P 11=some emptyScanBody
  h12 : lookup P 12=some rejectBody
  h14 : lookup P 14=some muScanBody
  h15 : lookup P 15=some muBody
  h9480 : lookup P 9480=some exitBody20
  h12000 : lookup P 12000=some selectGainRowsBody21
  h12001 : lookup P 12001=some growGainBody21
  h9651 : lookup P 9651=some gainShortChildBody20
  h9648 : lookup P 9648=some gainChildBody20

theorem grow_gain_code21 : GrowGainCode21 growGainProgram21 := by
  constructor
  · constructor
    · constructor <;> rfl
    all_goals (first | rfl | exact fun label body found => append_preserves_lookup20 selectGainRowsProgram21 growGainEntries21 label body (select_gain_code21.gain label body found))
  all_goals rfl

theorem grow_gain_preserves_children21 (P : Program) (code : GrowGainCode21 P) :
    PreservesLookup20 gainOtherChildrenProgram20 P ∧ PreservesLookup20 gainB1Program20 P := by
  constructor
  · intro label body found
    exact code.select.gain label body (append_preserves_lookup20 gainOtherChildrenProgram20 gainChooseExtra20 label body found)
  · intro label body found
    exact code.select.gain label body (append_preserves_lookup20 gainOtherChildrenProgram20 gainChooseExtra20 label body
      (append_preserves_lookup20 gainB1Program20 gainOtherChildrenExtra20 label body found))

def growGainLocalPrice21 {n : Nat} (P : Program) (initial : Flat19 n) (rows : List (Route n×Nat)) (current : State n) : Nat :=
  rejectFactor20 P n*(reject19 current).2+exitTime20 P n*(exit19 initial.domains current).2+
    selectGainRowsPrice21 P initial.domains (phaseFlat21 initial current) rows+
    (P.length+1)*(gainShortChildFee20 (phaseFlat21 initial current)+gainChildFee20 (phaseFlat21 initial current))+
    12*scalarCeiling (n+3)+10000*(P.length+1)

/-- An observer only: neither this number nor the source tree is machine input. -/
def growGainPrice21 {n : Nat} (P : Program) (initial : Flat19 n) (rows : List (Route n×Nat)) : Nat→State n→Nat
  | fuel,current =>
    let localPrice:=growGainLocalPrice21 P initial rows current
    if (reject19 current).1 then localPrice else
    if (exit19 initial.domains current).1 then localPrice else
    match fuel with
    | 0 => localPrice
    | k+1 =>
      match selectGainRows21 initial.domains (phaseFlat21 initial current) rows with
      | none => localPrice
      | some (v,c) =>
        localPrice+growGainPrice21 P initial rows k (shortChildC19 (phaseFlat21 initial current) v c).1.domains+
          growGainPrice21 P initial rows k (childC19 (phaseFlat21 initial current) v c).1.domains

theorem grow_gain_frames21 {n : Nat} (initial : Flat19 n) (current : State n) (v : Fin n) (c : Color)
    (hc : current.length≤3*n) (restricted : Restricts (sem current) (sem initial.domains)) :
    ((shortChildC19 (phaseFlat21 initial current) v c).1.domains.length≤3*n ∧
      Restricts (sem (shortChildC19 (phaseFlat21 initial current) v c).1.domains) (sem initial.domains)) ∧
    ((childC19 (phaseFlat21 initial current) v c).1.domains.length≤3*n ∧
      Restricts (sem (childC19 (phaseFlat21 initial current) v c).1.domains) (sem initial.domains)) := by
  have short:=(gain_short_child_shape20 (phaseFlat21 initial current) v c).1
  have long:=(gain_child_shape20 (phaseFlat21 initial current) v c).1
  refine ⟨⟨short.length_le.trans hc,?_⟩,⟨long.length_le.trans hc,?_⟩⟩
  · intro u a member
    exact restricted u a (short.subset member)
  · intro u a member
    exact restricted u a (long.subset member)

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
