import SmallDiameterColoring.C65Solver18

namespace SmallDiameterColoring.D3C65.Solver18
open Exec D3 Sampling Parameters18 Preliminary18 FiniteQuotient18

theorem equality_trial_shape18 (p : Problem18) (v z : Fin p.vertices) (b : Branch18 p)
    (hb : equalityTrial18 p v z=some b) : b.child.vertices+1=p.vertices := by
  cases p with
  | mk n G s =>
    cases n with
    | zero => exact v.elim0
    | succ k =>
      dsimp [equalityTrial18] at hb
      split at hb <;> try contradiction
      split at hb <;> try contradiction
      cases hb
      rfl

theorem equality_trial_sound18 (p : Problem18) (v z : Fin p.vertices) (b : Branch18 p)
    (hb : equalityTrial18 p v z=some b) (f : Coloring b.child.vertices)
    (hf : b.child.Valid f) : p.Valid (b.lift f) := by
  cases p with
  | mk n G s =>
    cases n with
    | zero => exact v.elim0
    | succ k =>
      dsimp [equalityTrial18] at hb
      split at hb <;> try contradiction
      rename_i hne
      split at hb <;> try contradiction
      rename_i hn
      cases hb
      exact (quotient_valid18 G s v z hne hn f).mp
        (((saturate_spec (quotientGraph18 G v z hne) _).2.2.2 f).mp hf)

theorem equality_trial_admissible18 (p : Problem18) (v z : Fin p.vertices) (b : Branch18 p)
    (hb : equalityTrial18 p v z=some b) (hp : Admissible18 p)
    (hr : reject b.child.state=false) : Admissible18 b.child := by
  cases p with
  | mk n G s =>
    cases n with
    | zero => exact v.elim0
    | succ k =>
      dsimp [equalityTrial18] at hb
      split at hb <;> try contradiction
      rename_i hne
      split at hb <;> try contradiction
      rename_i hn
      cases hb
      exact ⟨quotient_diameter18 G v z hne hn hp.1,(saturate_spec _ _).1,hr⟩

theorem equality_trial_measure18 (p : Problem18) (v z : Fin p.vertices) (b : Branch18 p)
    (hb : equalityTrial18 p v z=some b) (hz : Ternary p.state z) :
    b.child.measure+1≤p.measure := by
  cases p with
  | mk n G s =>
    cases n with
    | zero => exact v.elim0
    | succ k =>
      dsimp [equalityTrial18] at hb
      split at hb <;> try contradiction
      rename_i hne
      split at hb <;> try contradiction
      cases hb
      have bound := D2.mu_mono (quotientState18 s v z hne)
        (saturate (quotientGraph18 G v z hne) _) (saturate_spec _ _).2.1
      have loss := quotient_measure_exact18 s v z hne hz
      change mu (saturate (quotientGraph18 G v z hne) (quotientState18 s v z hne))+1≤mu s
      omega

theorem equality_trial_complete18 (p : Problem18) (v z : Fin p.vertices) (hne : v≠z)
    (f : Coloring p.vertices) (hf : p.Valid f) (same : f v=f z) :
    ∃b, equalityTrial18 p v z=some b ∧ reject b.child.state=false ∧
      ∃g : Coloring b.child.vertices, b.child.Valid g ∧ b.lift g=f := by
  cases p with
  | mk n G s =>
    cases n with
    | zero => exact v.elim0
    | succ k =>
      have hn : ¬G.graph.Adj v z := fun edge => hf.2 v z edge same
      obtain ⟨g,valid,expansion⟩ := (quotient_colorings_exact18 G s v z hne hn f).mpr ⟨hf,same⟩
      have propagated := ((saturate_spec (quotientGraph18 G v z hne) _).2.2.2 g).mpr valid
      let b : Branch18 ⟨k+1,G,s⟩ := ⟨⟨k,quotientGraph18 G v z hne,
        saturate (quotientGraph18 G v z hne) (quotientState18 s v z hne)⟩,
        fun h u => h (owner18 v z hne u)⟩
      refine ⟨b,?_,valid_not_reject _ _ g propagated,g,propagated,funext expansion⟩
      rw [equalityTrial18,dif_pos hne,if_pos hn]

end SmallDiameterColoring.D3C65.Solver18
