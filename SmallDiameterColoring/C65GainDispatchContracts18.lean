import SmallDiameterColoring.C65GainLeaf18

namespace SmallDiameterColoring.D3C65.Gain.Solver18
open Exec D3 Sampling Parameters18 Phase18

def Covered18 (p : Problem18) (bs : List (Branch18 p)) (f : Coloring p.vertices) : Prop :=
  ∃b∈bs,∃g,b.child.Models g ∧ b.lift g=f

theorem sameBranches_cover18 (p : Problem18) (states : List (Instance p.vertices)) (f : Coloring p.vertices) :
    Covered18 p (states.map (sameBranch18 p)) f ↔ ∃J∈states,Models J f := by
  constructor
  · rintro ⟨b,hb,g,valid,eq⟩
    obtain ⟨J,hj,he⟩ := List.mem_map.mp hb
    subst b
    change g=f at eq
    subst f
    exact ⟨J,hj,valid⟩
  · rintro ⟨J,hj,valid⟩
    exact ⟨sameBranch18 p J,List.mem_map.mpr ⟨J,hj,rfl⟩,f,valid,rfl⟩

theorem covered_append18 (p : Problem18) (as bs : List (Branch18 p)) (f : Coloring p.vertices) :
    Covered18 p (as++bs) f ↔ Covered18 p as f ∨ Covered18 p bs f := by
  simp only [Covered18,List.mem_append,or_and_right,exists_or]

theorem preliminary_coverage18 (p : Problem18) (r : Rule18 p.vertices)
    (eligible : Eligible18 p.data r) (f : Coloring p.vertices) :
    p.Models f ↔ Covered18 p (preliminaryBranches18 p r) f := by
  cases r with
  | b1 v =>
    rw [preliminaryBranches18,sameBranches_cover18]
    exact b1ChildrenGain_coverage18 p.data v f
  | path v =>
    let c := chooseColor p.data v (pathTargets18 p.data v)
    have eq : preliminaryBranches18 p (.path v)=
        ([shortChild p.data v c,child p.data v c]).map (sameBranch18 p) := rfl
    rw [eq,sameBranches_cover18]
    simpa using
      ((child_shortChild_cover p.data v c f).trans or_comm)
  | b4 x y h =>
    rcases p with ⟨n,I⟩
    cases n with
    | zero => exact Fin.elim0 x
    | succ k =>
      have ne : x≠y := eligible.2.2.1
      rw [preliminaryBranches18,covered_append18]
      have left : Covered18 ⟨k+1,I⟩ ((mergeTrial18 ⟨k+1,I⟩ x y h).toList) f ↔
          ∃d,Models (mergeGain18 I x y ne h) d ∧ mergeLift18 x y ne h d=f := by
        simp only [mergeTrial18,dif_pos ne,Option.toList_some,Covered18,List.mem_singleton,exists_eq_left,Problem18.Models]
      rw [left]
      have mapped : ((unequalColorPairs18 h).map (fun st => sameBranch18 ⟨k+1,I⟩ (twoChild I x y st.1 st.2)))=
          (((unequalColorPairs18 h).map (fun st => twoChild I x y st.1 st.2)).map (sameBranch18 ⟨k+1,I⟩)) := by
        rw [List.map_map]
        rfl
      rw [mapped,sameBranches_cover18]
      have right : (∃J∈(unequalColorPairs18 h).map (fun st => twoChild I x y st.1 st.2),Models J f) ↔
          ∃st∈unequalPairs h,Models (twoChild I x y st.1 st.2) f := by
        constructor
        · rintro ⟨J,hj,valid⟩
          obtain ⟨st,hst,eq⟩ := List.mem_map.mp hj
          subst J
          exact ⟨st,(unequalColorPairs_exact18 h st.1 st.2).mp hst,valid⟩
        · rintro ⟨st,hst,valid⟩
          exact ⟨_,List.mem_map.mpr ⟨st,(unequalColorPairs_exact18 h st.1 st.2).mpr hst,rfl⟩,valid⟩
      rw [right]
      exact gain_b4_finite_cover18 I x y ne h f

theorem expansion_coverage18 (p : Problem18) (admissible : Admissible18 p)
    (bs : List (Branch18 p)) (computed : expansion18 p=some bs) (f : Coloring p.vertices) :
    p.Models f ↔ Covered18 p bs f := by
  unfold expansion18 at computed
  split at computed
  · rename_i large
    cases sel : selectRule18 p.data with
    | some r =>
      simp only [sel,Option.some.injEq] at computed
      subst bs
      exact preliminary_coverage18 p r (selectRule_sound18 p.data r sel) f
    | none =>
      obtain ⟨trees,chosen,count,mass,cover,drop⟩ := gain_macro_budget18 p.data admissible.2.1 admissible.2.2 admissible.1
        (by simpa only [Problem18.measure,encodedState_measure] using large) (selectRule_quiet18 p.data sel)
      simp only [sel,chosen,Option.map_some,Option.some.injEq] at computed
      have equal : (trees.flatMap PhaseTree18.exits).map (sameBranch18 p)=bs := Option.some.inj computed
      subst bs
      rw [sameBranches_cover18]
      exact cover f
  · simp at computed

end SmallDiameterColoring.D3C65.Gain.Solver18
