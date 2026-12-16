import SmallDiameterColoring.C65GainTimeBound21
import SmallDiameterColoring.C65GainOrdinaryEmbeddingRAM20
import SmallDiameterColoring.C65OrdinaryControlArticle20

namespace SmallDiameterColoring.D3C65.Identity22
open Exec D3 Gain Gain.Physical19 Gain.Physical20 Gain.Control21
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
noncomputable section

/-- Identity correspondences, after the unchanged ordinary propagation. -/
def transformed22 {n : Nat} (G : EGraph n) (s : State n) : Flat19 n :=
  ordinaryFlat20 G (saturate G s)

theorem identity_normalize22 {n : Nat} (G : EGraph n) (s : State n) :
    normalizeLoops (ordinary G.graph (ordinaryLists20 s))=ordinary G.graph (ordinaryLists20 s) := by
  apply Gain.Storage18.instance_fields_ext18
  · funext u
    ext a
    simp [normalizeLoops,restrict,ordinary,G.graph.irrefl u]
  · rfl

theorem identity_closed22 {n : Nat} (G : EGraph n) (s : State n) (h : Saturated G s) :
    Closed (ordinary G.graph (ordinaryLists20 s)) := by
  intro u v a b single member forbidden
  have ab := (ordinary_table_mem20 G (ordinaryLists20 s) u v a b).mp forbidden
  have hs : SingletonAt (sem s) u a := by
    intro c
    change ordinaryLists20 s u={a} at single
    rw [←ordinary_lists_mem20, single]
    exact Finset.mem_singleton
  have hv : sem s v a := ab.2 ▸ ((ordinary_lists_mem20 s v b).mp member)
  exact h (u,a,v) ⟨hs,ab.1,hv⟩

theorem closed_move_none22 {n : Nat} (I : Instance n) (h : Closed I) : findClosureMove I=none := by
  cases eq:findClosureMove I with
  | none => rfl
  | some m =>
    have good:=findClosureMove_some I m eq
    exact False.elim (h _ _ _ _ good.1 good.2.1 good.2.2)

theorem identity_close22 {n : Nat} (G : EGraph n) (s : State n) (h : Saturated G s) :
    close (ordinary G.graph (ordinaryLists20 s))=ordinary G.graph (ordinaryLists20 s) := by
  unfold close closeC
  rw [identity_normalize22]
  rw [closeRawC,closed_move_none22 _ (identity_closed22 G s h)]

theorem transformed_canonical22 {n : Nat} (G : EGraph n) (s : State n) (hs : s.length≤3*n) :
    CanonicalFlat21 (transformed22 G s) :=
  ordinary_flat_shape20 G (saturate G s) ((saturate_spec G s).2.2.1.trans hs)

theorem transformed_models22 {n : Nat} (G : EGraph n) (s : State n) (f : Coloring n) :
    Models (decode19 (transformed22 G s)) f ↔ SmallDiameterColoring.Valid G.graph (sem s) f := by
  rw [transformed22,decode_ordinary_flat20,ordinary_models]
  simpa only [ordinary_lists_mem20] using (saturate_spec G s).2.2.2 f

theorem transformed_shadow22 {n : Nat} (G : EGraph n) (s : State n) :
    strongShadow (decode19 (transformed22 G s))=simpleOf G := by
  rw [transformed22,decode_ordinary_flat20]
  ext u v
  exact ordinary_shadow G.graph _ u v

theorem identity_mu22 {n : Nat} (G : EGraph n) (s : State n) :
    (ternarySet (ordinary G.graph (ordinaryLists20 s))).card=mu s := by
  rw [←encodedState_measure]
  unfold mu
  congr 1
  funext u
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,encodedState_ternary,Finset.eq_univ_iff_forall,
    ordinary_lists_mem20,Ternary,encodedState_sem,ordinary]

theorem transformed_measure22 {n : Nat} (G : EGraph n) (s : State n) :
    Gain.Solver18.articleMeasure18 (decode19 (transformed22 G s))=
      Solver18.articleMeasure18 G s := by
  rw [transformed22,decode_ordinary_flat20]
  unfold Gain.Solver18.articleMeasure18
  rw [identity_close22 G _ (saturate_spec G s).1,identity_mu22]
  rfl

/-- The specialized solver is a new composition; no equality with the old
ordinary search order or old ordinary runtime is asserted. -/
def solve22 {n : Nat} (G : EGraph n) (s : State n) : Option (Coloring n) :=
  Gain.Solver18.articleSolve18 (decode19 (transformed22 G s))

theorem solve_sound22 {n : Nat} (G : EGraph n) (s : State n)
    (hd : DiameterAtMostThree (simpleOf G)) (f : Coloring n) (h : solve22 G s=some f) :
    SmallDiameterColoring.Valid G.graph (sem s) f :=
  (transformed_models22 G s f).mp (Gain.Solver18.articleSolve_sound18 _
    (transformed_shadow22 G s ▸ hd) f h)

theorem solve_complete22 {n : Nat} (G : EGraph n) (s : State n)
    (hd : DiameterAtMostThree (simpleOf G)) :
    (∃f,solve22 G s=some f) ↔ ∃f,SmallDiameterColoring.Valid G.graph (sem s) f := by
  change (∃f,Gain.Solver18.articleSolve18 _=some f) ↔ _
  rw [Gain.Solver18.articleSolve_decides18 _ (transformed_shadow22 G s ▸ hd)]
  exact exists_congr (transformed_models22 G s)

end
end SmallDiameterColoring.D3C65.Identity22
