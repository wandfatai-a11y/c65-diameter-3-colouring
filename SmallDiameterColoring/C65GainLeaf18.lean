import SmallDiameterColoring.C65GainDispatcher18

namespace SmallDiameterColoring.D3C65.Gain.Solver18
open Exec D3 Sampling Parameters18 Phase18

theorem leaf_pinned_short18 {n : Nat} (I : Instance n) (guess : Coloring n) :
    shortLists (sampleChild I (ternaryVertices (encodedState I)) guess) := by
  intro u full
  let J := sampleChild I (ternaryVertices (encodedState I)) guess
  have shrink : J.dom u⊆I.dom u := ((close_spec _).2.2.1 u).trans (restrict_dom_subset I _ u)
  have original : I.dom u=Finset.univ := by
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    rw [←full]
    exact shrink
  have member : u∈ternaryVertices (encodedState I) := List.mem_filter.mpr
    ⟨by simp [List.mem_ofFn],decide_eq_true ((encodedState_ternary I u).mpr original)⟩
  have only : ∀c : Color,c=guess u := by
    intro c
    have hc : c∈J.dom u := by simp only [J,full,Finset.mem_univ]
    have hp := (close_spec (samplePin I (ternaryVertices (encodedState I)) guess)).2.2.1 u hc
    exact (of_decide_eq_true (Finset.mem_filter.mp hp).2).resolve_left (not_not_intro member)
  have bad : (0:Color)=1 := (only 0).trans (only 1).symm
  exact (by decide : (0:Color)≠1) bad

theorem leaf_sound18 {n : Nat} (I : Instance n) (f : Coloring n) (h : leaf18 I=some f) :
    Models I f := by
  obtain ⟨guess,hg,eq⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨w,hw,he⟩ := Option.map_eq_some_iff.mp eq
  have valid := terminal_sound _ (leaf_pinned_short18 I guess) w hw
  have old := ((sampleChild_models I _ guess w.query).mp valid).1
  exact he ▸ old

theorem leaf_complete18 {n : Nat} (I : Instance n) (h : ∃f,Models I f) :
    ∃f,leaf18 I=some f := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨guess,member,agree⟩ := colorings_complete (ternaryVertices (encodedState I)) f
  have pinned := (sampleChild_models I _ guess f).mpr ⟨hf,fun u hu => (agree u hu).symm⟩
  obtain ⟨w,hw,valid⟩ := terminal_complete _ (leaf_pinned_short18 I guess) ⟨f,pinned⟩
  cases he : leaf18 I with
  | some result => exact ⟨result,rfl⟩
  | none =>
    have impossible := (List.findSome?_eq_none_iff.mp he) guess member
    rw [hw] at impossible
    contradiction

theorem leaf_iff18 {n : Nat} (I : Instance n) :
    (∃f,leaf18 I=some f) ↔ ∃f,Models I f := by
  constructor
  · rintro ⟨f,hf⟩; exact ⟨f,leaf_sound18 I f hf⟩
  · exact leaf_complete18 I

end SmallDiameterColoring.D3C65.Gain.Solver18
