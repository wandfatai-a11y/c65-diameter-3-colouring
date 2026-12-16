import SmallDiameterColoring.C65OrdinaryThresholds20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec Preliminary18 Parameters18 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Parameters
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- Input is only the represented graph, represented domains, and number of vertices. -/
def computedSelectorBody20 : Expr :=
  .letE (.call 15 [.var 1,.var 2])
    (.letE (.call 9338 [.var 0])
      (.letE (.call 9339 [.var 1])
        (.call 9332 [.var 3,.var 4,.var 1,.var 0,.var 5])))

def computedSelectorTime20 (P : Program) (n L edges m : Nat) : Nat :=
  muTime P n+deltaTime20 P m+longTime20 P m+
    selectorTime20 P n L edges (delta18 m) (longThreshold18 m)+4*P.length+46

theorem computed_selector_execution20 {n : Nat} (P : Program) (code : SelectorCode20 P)
    (hmu : lookup P 15=some muBody) (hlog : lookup P 104=some logBody)
    (hroot : lookup P 9333=some sqrtLoopBody20) (hrootentry : lookup P 9334=some sqrtBody20)
    (hdelta : lookup P 9338=some deltaExpr20) (hlong : lookup P 9339=some longExpr20)
    (hselect : lookup P 9332=some selectorBody20)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun P [edgesVal G,stateVal s,.nat n] computedSelectorBody20
      (choiceOptionVal20 (select18 G s)) (computedSelectorTime20 P n s.length G.edges.length (mu s)) := by
  obtain ⟨tm,em,bm⟩ := mu_source_execution P code.ordinary.h0 code.ordinary.h14 code.ordinary.h100 code.ordinary.h101 s hs
  have muEq : (muC s).1=mu s := (muC_spec s).1
  rw [muEq] at em
  have argsM : Evals P [edgesVal G,stateVal s,.nat n] [.var 1,.var 2] [stateVal s,.nat n] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runM := Eval.call argsM hmu em
  obtain ⟨td,ed,bd⟩ := delta_execution20 P hlog hroot hrootentry (mu s)
  let env1 := [Value.nat (mu s),edgesVal G,stateVal s,.nat n]
  have argsD : Evals P env1 [.var 0] [.nat (mu s)] 3 :=
    Evals.cons (Eval.var rfl) (Evals.nil _)
  have runD := Eval.call argsD hdelta ed
  obtain ⟨te,ee,be⟩ := long_execution20 P hlog hroot hrootentry (mu s)
  let env2 := [Value.nat (delta18 (mu s)),.nat (mu s),edgesVal G,stateVal s,.nat n]
  have argsE : Evals P env2 [.var 1] [.nat (mu s)] 4 :=
    Evals.cons (Eval.var rfl) (Evals.nil _)
  have runE := Eval.call argsE hlong ee
  obtain ⟨ts,es,bs⟩ := selector_original_given_parameters20 P code G s hs he
  let env3 := [Value.nat (longThreshold18 (mu s)),.nat (delta18 (mu s)),.nat (mu s),edgesVal G,stateVal s,.nat n]
  have argsS : Evals P env3 [.var 3,.var 4,.var 1,.var 0,.var 5]
      [edgesVal G,stateVal s,.nat (delta18 (mu s)),.nat (longThreshold18 (mu s)),.nat n] 24 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
  have run := Eval.letE runM (Eval.letE runD (Eval.letE runE (Eval.call argsS hselect es)))
  exact ⟨_,run,by unfold computedSelectorTime20;omega⟩

def computedEntries20 : Program := [(9333,sqrtLoopBody20),(9334,sqrtBody20),
  (9338,deltaExpr20),(9339,longExpr20),(9343,computedSelectorBody20)]
def computedProgram20 : Program := selectorProgram20++computedEntries20

theorem computed_selector_code20 : SelectorCode20 computedProgram20 := by
  constructor
  · constructor <;> rfl
  · constructor <;> rfl
  all_goals rfl

theorem computed_selector_closed_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun computedProgram20 [edgesVal G,stateVal s,.nat n] computedSelectorBody20
      (choiceOptionVal20 (select18 G s))
      (computedSelectorTime20 computedProgram20 n s.length G.edges.length (mu s)) :=
  computed_selector_execution20 computedProgram20 computed_selector_code20 rfl rfl rfl rfl rfl rfl rfl G s hs he

end SmallDiameterColoring.D3C65.Ordinary20
