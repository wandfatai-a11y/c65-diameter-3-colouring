import Round23ArithmeticPointer
import SmallDiameterColoring.C65IdentityProgram22
import SmallDiameterColoring.C65OrdinaryControlArticle20
import SmallDiameterColoring.C65GainGlobalExecution21

namespace SmallDiameterColoring.SIM23
open SIM14 SIM14.Propagation Exec D3 D3C65
open SIM16.BinaryInput SIM16.Expansion
open SIM16.Binary CommonMemory14

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem c65_scalar_labels_free :
    ScalarLabelsFree D3C65.OrdinaryControl20.articleControlProgram20 :=
  scalar_labels_free_of_check _ (by decide)

theorem c65g_scalar_labels_free :
    ScalarLabelsFree D3C65.Gain.Control21.gainControlProgram21 :=
  scalar_labels_free_of_check _ (by decide)

theorem c65_identity_scalar_labels_free : ScalarLabelsFree D3C65.Identity22.program22 :=
  c65g_scalar_labels_free

open OrdinaryControl20 in
theorem c65_bit_eval {n : Nat} (g : EGraph n) (s : State n)
    (listCap : s.length ≤ 3*n) (edgeCap : g.edges.length ≤ n*n)
    (diameter : DiameterAtMostThree (simpleOf g)) :
    BitBoundedRun articleControlProgram20 [edgesVal g,stateVal s,.nat n] articleControlBody20
      (answerVal20 (Solver18.articleSolve18 g s)) (articlePrice20 g s) :=
  arithmetic_expand_bounded c65_scalar_labels_free
    (article_control_closed_execution20 g s listCap edgeCap diameter)

open Gain.Control21 Gain.Physical19 in
theorem c65g_bit_eval {n : Nat} (s : Flat19 n) (cap : CanonicalFlat21 s) :
    BitBoundedRun gainControlProgram21 [.nat n,stateVal s.domains,pairsVal s.tables] gainArticleBody21
      (answerVal21 (Gain.Solver18.articleSolve18 (decode19 s)))
      (gainArticlePrice21 gainControlProgram21 gainControlNodeTariff21 s) :=
  arithmetic_expand_bounded c65g_scalar_labels_free (gain_control_article_closed_execution21 s cap)

open Identity22 in
theorem c65_identity_bit_eval {n : Nat} (g : EGraph n) (s : State n)
    (listCap : s.length ≤ 3*n) (edgeCap : g.edges.length ≤ n*n) :
    BitBoundedRun program22 [edgesVal g,stateVal s,.nat n] entry22
      (Gain.Control21.answerVal21 (solve22 g s)) (languagePrice22 g s) :=
  arithmetic_expand_bounded c65_identity_scalar_labels_free (identity_program_execution22 g s listCap edgeCap)

open OrdinaryControl20 in
theorem c65_paid_bit_pointer {n : Nat} (g : EGraph n) (s : State n)
    (listCap : s.length ≤ 3*n) (edgeCap : g.edges.length ≤ n*n)
    (diameter : DiameterAtMostThree (simpleOf g)) :
    PaidBitPointerRun articleControlProgram20 [edgesVal g,stateVal s,.nat n] articleControlBody20
      (answerVal20 (Solver18.articleSolve18 g s)) (articlePrice20 g s) :=
  bounded_bit_pointer_execution (c65_bit_eval g s listCap edgeCap diameter)

open Gain.Control21 Gain.Physical19 in
theorem c65g_paid_bit_pointer {n : Nat} (s : Flat19 n) (cap : CanonicalFlat21 s) :
    PaidBitPointerRun gainControlProgram21 [.nat n,stateVal s.domains,pairsVal s.tables] gainArticleBody21
      (answerVal21 (Gain.Solver18.articleSolve18 (decode19 s)))
      (gainArticlePrice21 gainControlProgram21 gainControlNodeTariff21 s) :=
  bounded_bit_pointer_execution (c65g_bit_eval s cap)

open Identity22 in
theorem c65_identity_paid_bit_pointer {n : Nat} (g : EGraph n) (s : State n)
    (listCap : s.length ≤ 3*n) (edgeCap : g.edges.length ≤ n*n) :
    PaidBitPointerRun program22 [edgesVal g,stateVal s,.nat n] entry22
      (Gain.Control21.answerVal21 (solve22 g s)) (languagePrice22 g s) :=
  bounded_bit_pointer_execution (c65_identity_bit_eval g s listCap edgeCap)

#print axioms c65_scalar_labels_free
#print axioms c65g_scalar_labels_free
#print axioms c65_identity_scalar_labels_free
#print axioms c65_bit_eval
#print axioms c65g_bit_eval
#print axioms c65_identity_bit_eval
#print axioms c65_paid_bit_pointer
#print axioms c65g_paid_bit_pointer
#print axioms c65_identity_paid_bit_pointer

end SmallDiameterColoring.SIM23
