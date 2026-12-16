import SmallDiameterColoring.C65GainComputedSelector21
import SmallDiameterColoring.C65GainPreliminaryCanonical21
import SmallDiameterColoring.C65GainB4Canonical21

namespace SmallDiameterColoring.D3C65.Gain.Physical21
open Exec D3 Physical19 Physical20 Phase18 Control21 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15
open OrdinaryControl20
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def preliminaryRuleTag21 : Expr := .fst (.fst (.var 0))
def preliminaryRuleVertex21 : Expr := .fst (.snd (.fst (.var 0)))
def preliminaryRuleY21 : Expr := .fst (.snd (.snd (.fst (.var 0))))
def preliminaryRulePalette21 : Expr := .fst (.snd (.snd (.snd (.fst (.var 0)))))
def preliminaryChosenBody21 : Expr := .ite preliminaryRuleTag21
  (.ite (.bin .eq preliminaryRuleTag21 (.lit 1))
    (.call 14003 [.var 1,.var 2,.var 3,preliminaryRuleVertex21])
    (.call 15006 [.var 1,.var 2,.var 3,preliminaryRuleVertex21,preliminaryRuleY21,preliminaryRulePalette21]))
  (.call 14002 [.var 1,.var 2,.var 3,preliminaryRuleVertex21])
def preliminaryDispatcherBody21 : Expr := .letE (.call 11051 [.var 0,.var 1,.var 2])
  (.ite (.isnil (.var 0)) .nil (.letE preliminaryChosenBody21 (.pair (.var 0) .nil)))
def preliminaryDispatcherCore21 : Program := computedRuleProgram21++preliminaryEntries21++b4Entries21
def preliminaryDispatcherProgram21 : Program := preliminaryDispatcherCore21++[(14004,preliminaryDispatcherBody21)]

private theorem lookup_append21 (p extra : Program) (label : Nat) :
    lookup (p++extra) label=(lookup p label).or (lookup extra label) := by
  unfold lookup
  rw [List.find?_append,Option.map_or']

private theorem append_linked_preservation21 (base linked extra : Program)
    (keep:PreservesLookup20 base linked)
    (fresh:∀label∈extra.map Prod.fst,label∉linked.map Prod.fst) :
    PreservesLookup20 (base++extra) (linked++extra) := by
  intro label body found
  rw [lookup_append21] at found ⊢
  cases hb:lookup base label with
  | some old =>
      have same:old=body:=Option.some.inj (by simpa only [hb,Option.some_or] using found)
      subst body
      rw [keep label old hb]
      rfl
  | none =>
      have hx:lookup extra label=some body:=by simpa only [hb,Option.none_or] using found
      have absent:=fresh label (lookup_key_mem20 extra label body hx)
      cases hl:lookup linked label with
      | none => exact by simpa only [hl,Option.none_or] using hx
      | some old => exact False.elim (absent (lookup_key_mem20 linked label old hl))

theorem dispatcher_preserves_computed21 : PreservesLookup20 computedRuleProgram21 preliminaryDispatcherProgram21 := by
  intro label body found
  have h:=append_preserves_lookup20 computedRuleProgram21
    (preliminaryEntries21++b4Entries21++[(14004,preliminaryDispatcherBody21)]) label body found
  simpa only [preliminaryDispatcherProgram21,preliminaryDispatcherCore21,List.append_assoc] using h

theorem dispatcher_preserves_b4_21 : PreservesLookup20 b4Program21 preliminaryDispatcherProgram21 := by
  have base:PreservesLookup20 pathTargetsProgram21 computedRuleProgram21 := by
    intro label body found
    have a:=append_preserves_lookup20 pathTargetsProgram21 pathFindEntries21 label body found
    have b:=selector_preserves_path21 label body a
    exact append_preserves_lookup20 selectRuleProgram21 computedRuleEntries21 label body b
  have fresh:∀label∈(preliminaryEntries21++b4Entries21).map Prod.fst,
      label∉computedRuleProgram21.map Prod.fst := by
    intro label member
    change label∈[14000,14001,14002,14003,15000,15001,15002,15003,15004,15005,15006] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have link:=append_linked_preservation21 pathTargetsProgram21 computedRuleProgram21 (preliminaryEntries21++b4Entries21) base fresh
  have mid:PreservesLookup20 b4Program21 preliminaryDispatcherCore21 := by
    simpa only [b4Program21,preliminaryProgram21,preliminaryDispatcherCore21,List.append_assoc] using link
  intro label body found
  exact append_preserves_lookup20 preliminaryDispatcherCore21 [(14004,preliminaryDispatcherBody21)] label body (mid label body found)

theorem dispatcher_preserves_preliminary21 : PreservesLookup20 preliminaryProgram21 preliminaryDispatcherProgram21 := by
  intro label body found
  exact dispatcher_preserves_b4_21 label body (b4_preserves_preliminary21 label body found)

end SmallDiameterColoring.D3C65.Gain.Physical21
