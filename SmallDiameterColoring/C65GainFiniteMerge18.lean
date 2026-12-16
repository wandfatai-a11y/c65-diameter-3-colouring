import SmallDiameterColoring.C65GainPreliminary18
import SmallDiameterColoring.C65FiniteQuotient18

namespace SmallDiameterColoring.D3C65.Gain.Phase18
open Exec D3 FiniteQuotient18

def mergePalettes18 {k : Nat} (y : Fin (k+1)) (h : Palette) (u : Fin (k+1)) : Palette :=
  if u=y then h else Equiv.refl _

def mergeRep18 {k : Nat} (y : Fin (k+1)) (i : Fin k) : Fin (k+1) := (keptEquiv18 y i).val

theorem mergeRep_section18 {k : Nat} (x y : Fin (k+1)) (ne : x≠y) (i : Fin k) :
    owner18 x y ne (mergeRep18 y i)=i := by
  unfold owner18 mergeRep18
  rw [collapse_rep,Equiv.symm_apply_apply]

theorem merge_guard18 {k : Nat} (x y : Fin (k+1)) (ne : x≠y) (h : Palette) (f : Coloring (k+1)) :
    Guarded (owner18 x y ne) (mergePalettes18 y h) f ↔ f y=h (f x) := by
  constructor
  · intro guard
    have eq := guard x y (owner_equal18 x y ne)
    have t : f x=h.symm (f y) := by simpa [mergePalettes18,ne] using eq
    simpa only [Equiv.apply_symm_apply] using (congrArg h t).symm
  · intro eq u v owned
    have collapsed : collapse x y ne u=collapse x y ne v := (keptEquiv18 y).symm.injective owned
    rcases collapse_fibres x y ne u v collapsed with same|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · subst v; rfl
    · simp [mergePalettes18,ne,eq]
    · simp [mergePalettes18,ne,eq]

def mergeGain18 {k : Nat} (I : Instance (k+1)) (x y : Fin (k+1)) (ne : x≠y) (h : Palette) : Instance k :=
  close (quotient I (owner18 x y ne) (mergePalettes18 y h))

def mergeLift18 {k : Nat} (x y : Fin (k+1)) (ne : x≠y) (h : Palette) (d : Coloring k) : Coloring (k+1) :=
  lift (owner18 x y ne) (mergePalettes18 y h) d

theorem mergeGain_models18 {k : Nat} (I : Instance (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (h : Palette) (d : Coloring k) :
    Models (mergeGain18 I x y ne h) d ↔ Models I (mergeLift18 x y ne h d) :=
  ((close_spec _).2.1 d).trans (quotient_models_exact I _ _ d)

theorem mergeGain_guarded_exact18 {k : Nat} (I : Instance (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (h : Palette) (f : Coloring (k+1)) :
    (∃d,Models (mergeGain18 I x y ne h) d ∧ mergeLift18 x y ne h d=f) ↔
      Models I f ∧ f y=h (f x) := by
  constructor
  · rintro ⟨d,valid,eq⟩
    have model := (mergeGain_models18 I x y ne h d).mp valid
    have guard := (merge_guard18 x y ne h (mergeLift18 x y ne h d)).mp
      (lifted_guarded _ _ d)
    rw [eq] at model guard
    exact ⟨model,guard⟩
  · rintro ⟨model,guard⟩
    have guarded := (merge_guard18 x y ne h f).mpr guard
    let d := descend (mergeRep18 y) (mergePalettes18 y h) f
    have expands : mergeLift18 x y ne h d=f :=
      guarded_lift_descend _ _ (mergeRep_section18 x y ne) _ f guarded
    refine ⟨d,(mergeGain_models18 I x y ne h d).mpr ?_,expands⟩
    rw [expands]
    exact model

theorem mergeGain_closed18 {k : Nat} (I : Instance (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (h : Palette) : Closed (mergeGain18 I x y ne h) := (close_spec _).1

theorem mergeGain_measure18 {k : Nat} (I : Instance (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (h : Palette) (hx : x∈ternarySet I) (hy : y∈ternarySet I) :
    (ternarySet (mergeGain18 I x y ne h)).card+1≤(ternarySet I).card := by
  have raw := quotient_two_ternaries_drop I (owner18 x y ne) (mergePalettes18 y h)
    (owner_surjective18 x y ne) x y ne hx hy (owner_equal18 x y ne)
  have closedBound := measure_mono18 (quotient I (owner18 x y ne) (mergePalettes18 y h))
    (mergeGain18 I x y ne h) (close_spec _).2.2.1
  omega

theorem mergeGain_diameter18 {k : Nat} (I : Instance (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (h : Palette) (hd : DiameterAtMostThree (strongShadow I)) :
    DiameterAtMostThree (strongShadow (mergeGain18 I x y ne h)) := by
  have eq := congrArg simpleOf (close_shadow_frozen (quotient I (owner18 x y ne) (mergePalettes18 y h)))
  simp only [shadowGraph_simple] at eq
  unfold mergeGain18
  rw [eq]
  exact quotient_shadow_diameter I _ _ (owner_surjective18 x y ne) hd

-- Includes adjacent pairs: all induced unary loop restrictions and parallel
-- forbidden cells are retained by quotient17, before actual closure.
theorem gain_b4_finite_cover18 {k : Nat} (I : Instance (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (h : Palette) (f : Coloring (k+1)) :
    Models I f ↔ (∃d,Models (mergeGain18 I x y ne h) d ∧ mergeLift18 x y ne h d=f) ∨
      ∃st∈unequalPairs h,Models (twoChild I x y st.1 st.2) f := by
  rw [mergeGain_guarded_exact18]
  exact b4_pin_cover I x y h f

end SmallDiameterColoring.D3C65.Gain.Phase18
