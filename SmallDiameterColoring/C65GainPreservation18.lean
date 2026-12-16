import SmallDiameterColoring.C65GainDispatchContracts18

namespace SmallDiameterColoring.D3C65.Gain.Solver18
open Exec D3 Sampling Parameters18 Phase18

def Core18 (p : Problem18) : Prop := DiameterAtMostThree (strongShadow p.data) ∧ Closed p.data

theorem sameBranch_core18 (p : Problem18) (J : Instance p.vertices)
    (hd : DiameterAtMostThree (strongShadow p.data)) (tables : J.forbidden=p.data.forbidden)
    (closed : Closed J) : Core18 (sameBranch18 p J).child := by
  have eq := congrArg simpleOf (same_shadow p.data J tables)
  simp only [shadowGraph_simple] at eq
  exact ⟨eq ▸ hd,closed⟩

theorem mergeTrial_core18 (p : Problem18) (x y : Fin p.vertices) (h : Palette)
    (hd : DiameterAtMostThree (strongShadow p.data)) (b : Branch18 p)
    (hb : b∈(mergeTrial18 p x y h).toList) : Core18 b.child := by
  rcases p with ⟨n,I⟩
  cases n with
  | zero => exact Fin.elim0 x
  | succ k =>
    by_cases ne : x≠y
    · simp only [mergeTrial18,dif_pos ne,Option.toList_some] at hb
      have eq := List.mem_singleton.mp hb
      subst b
      exact ⟨mergeGain_diameter18 I x y ne h hd,mergeGain_closed18 I x y ne h⟩
    · simp only [mergeTrial18,dif_neg ne,Option.toList_none] at hb
      cases hb

theorem preliminary_core18 (p : Problem18) (r : Rule18 p.vertices)
    (hd : DiameterAtMostThree (strongShadow p.data)) (b : Branch18 p)
    (hb : b∈preliminaryBranches18 p r) : Core18 b.child := by
  cases r with
  | b1 v =>
    obtain ⟨J,hj,eq⟩ := List.mem_map.mp hb
    subst b
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp hj
    subst J
    exact sameBranch_core18 p _ hd (child_tables p.data v c) (close_spec _).1
  | path v =>
    let c := chooseColor p.data v (pathTargets18 p.data v)
    have mem : b=sameBranch18 p (shortChild p.data v c) ∨ b=sameBranch18 p (child p.data v c) := by simpa [preliminaryBranches18,c] using hb
    rcases mem with rfl|rfl
    · exact sameBranch_core18 p _ hd (close_spec _).2.2.2.1 (close_spec _).1
    · exact sameBranch_core18 p _ hd (child_tables p.data v c) (close_spec _).1
  | b4 x y h =>
    rcases List.mem_append.mp hb with merged|pinned
    · exact mergeTrial_core18 p x y h hd b merged
    · obtain ⟨st,hst,eq⟩ := List.mem_map.mp pinned
      subst b
      exact sameBranch_core18 p _ hd (twoChild_tables p.data x y st.1 st.2) (close_spec _).1

theorem expansion_core18 (p : Problem18) (admissible : Admissible18 p)
    (bs : List (Branch18 p)) (computed : expansion18 p=some bs)
    (b : Branch18 p) (hb : b∈bs) : Core18 b.child := by
  unfold expansion18 at computed
  split at computed
  · rename_i large
    cases sel : selectRule18 p.data with
    | some r =>
      simp only [sel,Option.some.injEq] at computed
      subst bs
      exact preliminary_core18 p r admissible.1 b hb
    | none =>
      obtain ⟨seeds,paths,trees,size,ready,chosen,eq,len,cover,exits⟩ :=
        gain_phase_concrete18 p.data admissible.2.1 admissible.2.2 admissible.1
          (by simpa only [Problem18.measure,encodedState_measure] using large) (selectRule_quiet18 p.data sel)
      simp only [sel,chosen] at computed
      have equal : (trees.flatMap PhaseTree18.exits).map (sameBranch18 p)=bs := Option.some.inj computed
      subst bs
      obtain ⟨J,hj,eq⟩ := List.mem_map.mp hb
      subst b
      obtain ⟨t,ht,hjt⟩ := List.mem_flatMap.mp hj
      obtain ⟨closed,_,_,tables,_⟩ := exits t ht J hjt
      exact sameBranch_core18 p J admissible.1 tables closed
  · simp at computed

theorem models_not_rejected18 {n : Nat} (I : Instance n) (h : ∃f,Models I f) : rejected I=false := by
  cases hr : rejected I with
  | false => rfl
  | true => exact False.elim (rejected_sound I hr h)

end SmallDiameterColoring.D3C65.Gain.Solver18
