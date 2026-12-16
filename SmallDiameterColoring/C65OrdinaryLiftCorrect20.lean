import SmallDiameterColoring.C65OrdinaryReconstruction20

namespace SmallDiameterColoring.D3C65.Reconstruction20
open Exec SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 Reconstruction19 FiniteQuotient18
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def coloringWords20 {n : Nat} (f : Coloring n) : List Nat :=
  (List.finRange n).map (fun v => (f v).val)

theorem coloring_word_query20 {n : Nat} (f : Coloring n) (u : Fin n) :
    (coloringWords20 f).getD u.val 0=(f u).val := by
  have bound : u.val<(coloringWords20 f).length := by simp only [coloringWords20,List.length_map,List.length_finRange];exact u.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
  simp [coloringWords20]

theorem lifted_words_source20 {k : Nat} (v y : Fin (k+1)) (hne : v≠y) (f : Coloring k) :
    liftedWords20 v y (coloringWords20 f)=coloringWords20 (f ∘ owner18 v y hne) := by
  unfold liftedWords20 coloringWords20
  apply List.map_congr_left
  intro u member
  rw [owner_nat_source19 v y hne u]
  exact coloring_word_query20 f (owner18 v y hne u)

theorem lift_time_polynomial20 (P : Program) (n : Nat) :
    liftTime20 P n≤1000000000000*(P.length+1)*(n+5)^8 := by
  have hr:=rangeTime_bound P n
  unfold liftTime20 liftVertexTime20 colorAtFactor20 ownerBudget19 loopFactor scalarCeiling at *
  generalize P.length=K at hr ⊢
  ring_nf at hr ⊢
  omega

/-- The finite child color list is traversed, copied and expanded by the owner
map. Functional composition appears only in the mathematical specification. -/
theorem quotient_reconstruction_execution20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (v y : Fin (k+1)) (hne : v≠y) (hn : ¬G.graph.Adj v y) (f : Coloring k)
    (valid : Valid (quotientGraph18 G v y hne).graph (sem (quotientState18 s v y hne)) f) :
    BoundedRun reconstructionProgram20 [.nat v.val,.nat y.val,colorWords20 (coloringWords20 f),.nat (k+1)] liftBody20
      (colorWords20 (coloringWords20 (f ∘ owner18 v y hne)))
      (1000000000000*(reconstructionProgram20.length+1)*(k+1+5)^8) ∧
    Valid G.graph (sem s) (f ∘ owner18 v y hne) := by
  obtain ⟨t,ev,bt⟩:=lift_materialized_execution20 v y hne (coloringWords20 f)
  rw [lifted_words_source20 v y hne f] at ev
  exact ⟨⟨t,ev,bt.trans (lift_time_polynomial20 _ _)⟩,(quotient_valid18 G s v y hne hn f).mp valid⟩

end SmallDiameterColoring.D3C65.Reconstruction20
