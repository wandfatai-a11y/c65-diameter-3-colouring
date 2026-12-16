import SmallDiameterColoring.C65GainPreservation18

namespace SmallDiameterColoring.D3C65.Gain.Solver18
open Exec D3 Sampling Parameters18 Phase18

theorem thresholds_positive18 {m : Nat} (hm : 0<m) : 0<delta18 m ∧ 0<longThreshold18 m := by
  have cover := SmallDiameterColoring.C65.Parameters17.ceil_cover m (q18 m)
    (SmallDiameterColoring.C65.Parameters17.q_pos (by decide : 0<32) m)
  change m≤q18 m*delta18 m at cover
  have dp : 0<delta18 m := by
    by_contra h
    have zero : delta18 m=0 := by omega
    rw [zero,Nat.mul_zero] at cover
    omega
  have le : delta18 m≤longThreshold18 m := SmallDiameterColoring.C65.Parameters17.delta_le_long (by decide : 0<32)
  exact ⟨dp,dp.trans_le le⟩

theorem mergeTrial_measure18 (p : Problem18) (x y : Fin p.vertices) (h : Palette)
    (hx : p.data.dom x=Finset.univ) (hy : p.data.dom y=Finset.univ)
    (b : Branch18 p) (hb : b∈(mergeTrial18 p x y h).toList) : b.child.measure+1≤p.measure := by
  rcases p with ⟨n,I⟩
  cases n with
  | zero => exact x.elim0
  | succ k =>
    by_cases ne : x≠y
    · simp only [mergeTrial18,dif_pos ne,Option.toList_some,List.mem_singleton] at hb
      subst b
      exact mergeGain_measure18 I x y ne h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
    · simp [mergeTrial18,ne] at hb

/-- Raw attempts are nonincreasing; surviving attempts lose at least one ternary. -/
theorem preliminary_measure18 (p : Problem18) (r : Rule18 p.vertices)
    (eligible : Eligible18 p.data r) (hm : 0<p.measure) (b : Branch18 p)
    (hb : b∈preliminaryBranches18 p r) :
    b.child.measure≤p.measure ∧ (rejected b.child.data=false → b.child.measure<p.measure) := by
  have thresholds := thresholds_positive18 hm
  cases r with
  | b1 v =>
    obtain ⟨J,hj,rfl⟩ := List.mem_map.mp hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hj
    refine ⟨measure_mono18 p.data _ (child_dom_subset p.data v c),?_⟩
    intro survives
    have progress := b1Gain_progress18 p.data v c _ eligible survives
    simp only [Problem18.measure,sameBranch18,encodedState_measure] at progress thresholds ⊢
    omega
  | path v =>
    let c := chooseColor p.data v (pathTargets18 p.data v)
    have mem : b=sameBranch18 p (shortChild p.data v c) ∨ b=sameBranch18 p (child p.data v c) := by
      simpa [preliminaryBranches18,c] using hb
    obtain ⟨cover,short,long⟩ := path_branch_contract18 p.data v eligible.1
    have fullCount : 0<(pathTargets18 p.data v).card := by
      have he : longThreshold18 p.measure≤(pathTargets18 p.data v).card := by
        simpa only [Problem18.measure,encodedState_measure] using eligible.2
      omega
    have third : 0<ceilThird (pathTargets18 p.data v).card := by
      have bound := (ceilThird_le_iff _ _).mp (le_refl (ceilThird (pathTargets18 p.data v).card))
      omega
    rcases mem with rfl|rfl
    · change (ternarySet (shortChild p.data v c)).card≤p.measure ∧
        (rejected (shortChild p.data v c)=false → (ternarySet (shortChild p.data v c)).card<p.measure)
      change (ternarySet (shortChild p.data v c)).card+1≤p.measure at short
      exact ⟨by omega,by intro _; omega⟩
    · refine ⟨measure_mono18 p.data _ (child_dom_subset p.data v c),?_⟩
      intro survives
      have drop := long survives
      change (ternarySet (child p.data v c)).card+ceilThird (pathTargets18 p.data v).card≤p.measure at drop
      change (ternarySet (child p.data v c)).card<p.measure
      omega
  | b4 x y h =>
    rcases List.mem_append.mp hb with merged|pinned
    · have drop := mergeTrial_measure18 p x y h eligible.1 eligible.2.1 b merged
      exact ⟨by omega,by intro _; omega⟩
    · obtain ⟨st,hst,rfl⟩ := List.mem_map.mp pinned
      refine ⟨measure_mono18 p.data _ (twoChild_dom_subset p.data x y st.1 st.2),?_⟩
      intro survives
      have unequal := (unequalPairs_exact h st.1 st.2).mp ((unequalColorPairs_exact18 h st.1 st.2).mp hst)
      have progress := twoChild_gain_b4_progress p.data (preferred18 p.data) (preferred_correct18 p.data)
        x y h st.1 st.2 unequal survives
      have he : longThreshold18 p.measure≤(classTargets p.data (preferred18 p.data) x y h).card := by
        simpa only [Problem18.measure,encodedState_measure] using eligible.2.2.2
      change (ternarySet (twoChild p.data x y st.1 st.2)).card<p.measure
      change (ternarySet (twoChild p.data x y st.1 st.2)).card+_≤p.measure at progress
      omega

theorem expansion_measure18 (p : Problem18) (hp : Admissible18 p) (bs : List (Branch18 p))
    (computed : expansion18 p=some bs) (b : Branch18 p) (hb : b∈bs) :
    b.child.measure≤p.measure ∧ (rejected b.child.data=false → b.child.measure<p.measure) := by
  unfold expansion18 at computed
  split at computed
  · rename_i large
    have positive := (quantitative18 p.measure large).positive
    cases sel : selectRule18 p.data with
    | some r =>
      simp only [sel,Option.some.injEq] at computed
      subst bs
      exact preliminary_measure18 p r (selectRule_sound18 p.data r sel) positive b hb
    | none =>
      obtain ⟨seeds,paths,trees,size,ready,chosen,eq,len,cover,exits⟩ :=
        gain_phase_concrete18 p.data hp.2.1 hp.2.2 hp.1
          (by simpa only [Problem18.measure,encodedState_measure] using large) (selectRule_quiet18 p.data sel)
      simp only [sel,chosen] at computed
      have equal : (trees.flatMap PhaseTree18.exits).map (sameBranch18 p)=bs := Option.some.inj computed
      subst bs
      obtain ⟨J,hj,rfl⟩ := List.mem_map.mp hb
      obtain ⟨t,ht,hjt⟩ := List.mem_flatMap.mp hj
      obtain ⟨closed,survives,shrinks,tables,drop⟩ := exits t ht J hjt
      have sub : ternarySet J⊆ternarySet p.data := by
        intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        apply Finset.Subset.antisymm (Finset.subset_univ _)
        rw [←(Finset.mem_filter.mp hu).2]
        exact shrinks u
      have count : lost18 p.data J+(ternarySet J).card=(ternarySet p.data).card :=
        Finset.card_sdiff_add_card_eq_card sub
      change (ternarySet J).card≤(ternarySet p.data).card ∧
        (rejected J=false → (ternarySet J).card<(ternarySet p.data).card)
      exact ⟨by omega,by intro _; omega⟩
  · simp at computed

theorem expansion_raw_measure18 (p : Problem18) (hp : Admissible18 p) (bs : List (Branch18 p))
    (computed : expansion18 p=some bs) (b : Branch18 p) (hb : b∈bs) : b.child.measure≤p.measure :=
  (expansion_measure18 p hp bs computed b hb).1

theorem expansion_surviving18 (p : Problem18) (hp : Admissible18 p) (bs : List (Branch18 p))
    (computed : expansion18 p=some bs) (b : Branch18 p) (hb : b∈bs)
    (hr : rejected b.child.data=false) : Admissible18 b.child ∧ b.child.measure<p.measure := by
  have core := expansion_core18 p hp bs computed b hb
  exact ⟨⟨core.1,core.2,hr⟩,(expansion_measure18 p hp bs computed b hb).2 hr⟩

theorem large_expands18 (p : Problem18) (hp : Admissible18 p) (large : largeCheck18 p.measure=true) :
    ∃bs,expansion18 p=some bs := by
  cases sel : selectRule18 p.data with
  | some r => exact ⟨preliminaryBranches18 p r,by simp [expansion18,large,sel]⟩
  | none =>
    obtain ⟨seeds,paths,trees,size,ready,chosen,eq,len,cover,exits⟩ :=
      gain_phase_concrete18 p.data hp.2.1 hp.2.2 hp.1
        (by simpa only [Problem18.measure,encodedState_measure] using large) (selectRule_quiet18 p.data sel)
    exact ⟨(trees.flatMap PhaseTree18.exits).map (sameBranch18 p),by simp [expansion18,large,sel,chosen]⟩

end SmallDiameterColoring.D3C65.Gain.Solver18
