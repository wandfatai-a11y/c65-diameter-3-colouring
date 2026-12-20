import Round24CostPrice
import Round23ArticleBridge
import Round23ArithmeticApplications

namespace SmallDiameterColoring.SIM24
open SIM14 (Program Expr Value listVal)
open SIM14.Propagation CommonMemory14 Exec D3 D3C65 SIM23
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem boundary_lowered_with_exact_tariff {p : Program} {env : List Value}
    {e : Expr} {out : Value} {bound cw T : Nat} (free : ScalarLabelsFree p)
    (source : BoundedRun p env e out bound)
    (target : ArticleBoundary p e cw (listVal env) out T) :
    PaidBitPointerRun p env e out T := by
  obtain ⟨t, ev, _⟩ := source
  obtain ⟨_, hp, addr, charge, priced, _, _, _, total⟩ := target
  exact bit_pointer_of_certified_charge free ev (initialize_representation15 [] _).1 priced (by omega)

open OrdinaryControl20 in
theorem ordinary_lowered_with_exact_tariff {n : Nat} (g : EGraph n) (s : State n)
    (sc : s.length ≤ 3*n) (gc : g.edges.length ≤ n*n) (diameter : DiameterAtMostThree (simpleOf g))
    {T : Nat} (run : ArticleRAMExecution20 g s T) :
    PaidBitPointerRun articleControlProgram20 [edgesVal g,stateVal s,.nat n] articleControlBody20
      (answerVal20 (Solver18.articleSolve18 g s)) T :=
  boundary_lowered_with_exact_tariff c65_scalar_labels_free
    (article_control_closed_execution20 g s sc gc diameter) (ordinary_article_boundary g s run)

open Gain.Control21 Gain.Physical19 in
theorem gain_lowered_with_exact_tariff {n : Nat} (s : Flat19 n) (cap : CanonicalFlat21 s)
    {T : Nat} (run : GainArticleRAMExecution21 s T) :
    PaidBitPointerRun gainControlProgram21 [.nat n,stateVal s.domains,pairsVal s.tables] gainArticleBody21
      (answerVal21 (Gain.Solver18.articleSolve18 (decode19 s))) T :=
  boundary_lowered_with_exact_tariff c65g_scalar_labels_free
    (gain_control_article_closed_execution21 s cap) (gain_article_boundary s run)

open Identity22 in
theorem identity_lowered_with_exact_tariff {n : Nat} (g : EGraph n) (s : State n)
    (sc : s.length ≤ 3*n) (gc : g.edges.length ≤ n*n)
    {T : Nat} (run : RAMExecution22 g s T) :
    PaidBitPointerRun program22 [edgesVal g,stateVal s,.nat n] entry22
      (Gain.Control21.answerVal21 (solve22 g s)) T :=
  boundary_lowered_with_exact_tariff c65_identity_scalar_labels_free
    (identity_program_execution22 g s sc gc) (identity_article_boundary g s run)

#print axioms ordinary_lowered_with_exact_tariff
#print axioms gain_lowered_with_exact_tariff
#print axioms identity_lowered_with_exact_tariff

end SmallDiameterColoring.SIM24
