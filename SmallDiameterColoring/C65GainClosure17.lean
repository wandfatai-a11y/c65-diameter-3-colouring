import SmallDiameterColoring.C65GainBridge17

namespace SmallDiameterColoring.D3C65.Gain
open scoped BigOperators

def listMass {n : Nat} (I : Instance n) : Nat := ∑u : Fin n,(I.dom u).card

theorem listMass_bound {n : Nat} (I : Instance n) : listMass I≤3*n := by
  have each : ∀u : Fin n,(I.dom u).card≤3 := fun u =>
    (Finset.card_le_univ _).trans (by decide)
  have h := Finset.sum_le_sum (fun u (_ : u∈(Finset.univ : Finset (Fin n))) => each u)
  simpa only [listMass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm] using h

theorem restrict_dom_subset {n : Nat} (I : Instance n) (keep : Fin n → Color → Bool) (u : Fin n) :
    (restrict I keep).dom u⊆I.dom u := Finset.filter_subset _ _

theorem restrict_mass_le {n : Nat} (I : Instance n) (keep : Fin n → Color → Bool) :
    listMass (restrict I keep)≤listMass I :=
  Finset.sum_le_sum (fun u _ => Finset.card_le_card (restrict_dom_subset I keep u))

theorem erase_dom_target {n : Nat} (I : Instance n) (u : Fin n) (a : Color) :
    (erase I u a).dom u=(I.dom u).erase a := by
  ext c
  simp [erase,restrict,and_comm]

theorem erase_mass_lt {n : Nat} (I : Instance n) (u : Fin n) (a : Color) (ha : a∈I.dom u) :
    listMass (erase I u a)<listMass I := by
  apply Finset.sum_lt_sum
  · intro v hv
    exact Finset.card_le_card (restrict_dom_subset I _ v)
  · refine ⟨u,Finset.mem_univ _,?_⟩
    rw [erase_dom_target]
    exact Finset.card_erase_lt_of_mem ha

abbrev ClosureMove (n : Nat) := Fin n × Color × Fin n × Color

def closureMoves (n : Nat) : List (ClosureMove n) :=
  ((List.finRange n).product (List.finRange 3)).product ((List.finRange n).product (List.finRange 3)) |>.map
    (fun p => (p.1.1,p.1.2,p.2.1,p.2.2))

theorem closureMoves_complete {n : Nat} (m : ClosureMove n) : m∈closureMoves n := by
  rcases m with ⟨u,a,v,b⟩
  apply List.mem_map.mpr
  refine ⟨((u,a),(v,b)),?_,rfl⟩
  simp [List.mem_product,List.mem_ofFn]

theorem closureMoves_length (n : Nat) : (closureMoves n).length=9*n*n := by
  have inner : ((List.finRange n).product (List.finRange 3)).length=n*3 := by
    change ((List.finRange n) ×ˢ (List.finRange 3)).length=n*3
    simp [List.length_product]
  unfold closureMoves
  rw [List.length_map]
  change (((List.finRange n) ×ˢ (List.finRange 3)) ×ˢ
    ((List.finRange n) ×ˢ (List.finRange 3))).length=9*n*n
  simp only [List.length_product]
  simp only [List.length_finRange]
  ring

def ClosureEligible {n : Nat} (I : Instance n) (m : ClosureMove n) : Prop :=
  I.dom m.1={m.2.1} ∧ m.2.2.2∈I.dom m.2.2.1 ∧ (m.2.1,m.2.2.2)∈I.forbidden m.1 m.2.2.1

instance {n : Nat} (I : Instance n) (m : ClosureMove n) : Decidable (ClosureEligible I m) :=
  inferInstanceAs (Decidable (I.dom m.1={m.2.1} ∧ m.2.2.2∈I.dom m.2.2.1 ∧
    (m.2.1,m.2.2.2)∈I.forbidden m.1 m.2.2.1))

def findClosureMove {n : Nat} (I : Instance n) : Option (ClosureMove n) :=
  (closureMoves n).find? (fun m => decide (ClosureEligible I m))

theorem findClosureMove_some {n : Nat} (I : Instance n) (m : ClosureMove n)
    (h : findClosureMove I=some m) : ClosureEligible I m := by
  have good : decide (ClosureEligible I m)=true :=
    List.find?_some (p := fun m => decide (ClosureEligible I m)) h
  exact of_decide_eq_true good

theorem findClosureMove_none {n : Nat} (I : Instance n) (h : findClosureMove I=none) : Closed I := by
  intro u v a b hs hb bad
  have none := List.find?_eq_none.mp h (u,a,v,b) (closureMoves_complete _)
  exact none (decide_eq_true ⟨hs,hb,bad⟩)

def deleteClosureMove {n : Nat} (I : Instance n) (m : ClosureMove n) : Instance n :=
  erase I m.2.2.1 m.2.2.2

theorem deleteClosureMove_models {n : Nat} (I : Instance n) (m : ClosureMove n)
    (hm : ClosureEligible I m) (c : Fin n → Color) :
    Models (deleteClosureMove I m) c ↔ Models I c := by
  rw [deleteClosureMove,erase_models]
  constructor
  · exact And.left
  · intro hc
    have source : c m.1=m.2.1 := Finset.mem_singleton.mp (hm.1 ▸ hc.1 m.1)
    refine ⟨hc,?_⟩
    intro target
    exact hc.2 m.1 m.2.2.1 (by simpa only [source,target] using hm.2.2)

def closeRawC {n : Nat} (I : Instance n) : Instance n × Nat :=
  match h : findClosureMove I with
  | none => (I,0)
  | some m => let next := closeRawC (deleteClosureMove I m); (next.1,next.2+1)
termination_by listMass I
decreasing_by exact erase_mass_lt I _ _ (findClosureMove_some I m h).2.1

theorem closeRawC_spec {n : Nat} (I : Instance n) :
    Closed (closeRawC I).1 ∧
    (∀c,Models (closeRawC I).1 c ↔ Models I c) ∧
    (∀u,(closeRawC I).1.dom u⊆I.dom u) ∧
    (closeRawC I).1.forbidden=I.forbidden ∧ (closeRawC I).2≤listMass I := by
  rw [closeRawC]
  split
  · rename_i h
    exact ⟨findClosureMove_none I h,fun _ => Iff.rfl,fun _ => Finset.Subset.refl _,rfl,Nat.zero_le _⟩
  · rename_i m h
    have eligible := findClosureMove_some I m h
    obtain ⟨closed,models,shrinks,tables,bound⟩ := closeRawC_spec (deleteClosureMove I m)
    have dec := erase_mass_lt I _ _ eligible.2.1
    exact ⟨closed,fun c => (models c).trans (deleteClosureMove_models I m eligible c),
      fun u => (shrinks u).trans (restrict_dom_subset I _ u),tables,by
        dsimp only [deleteClosureMove] at bound ⊢; omega⟩
termination_by listMass I
decreasing_by
  all_goals
    unfold deleteClosureMove
    apply erase_mass_lt
    exact (findClosureMove_some _ _ (by assumption)).2.1

def closeC {n : Nat} (I : Instance n) : Instance n × Nat := closeRawC (normalizeLoops I)
def close {n : Nat} (I : Instance n) : Instance n := (closeC I).1

theorem close_spec {n : Nat} (I : Instance n) : Closed (close I) ∧
    (∀c,Models (close I) c ↔ Models I c) ∧
    (∀u,(close I).dom u⊆I.dom u) ∧
    (close I).forbidden=I.forbidden ∧ (closeC I).2≤3*n := by
  obtain ⟨closed,models,shrinks,tables,bound⟩ := closeRawC_spec (normalizeLoops I)
  exact ⟨closed,fun c => (models c).trans (normalizeLoops_models I c),
    fun u => (shrinks u).trans (restrict_dom_subset I _ u),tables,
    bound.trans (listMass_bound _)⟩

theorem close_total_removals_bound {n : Nat} (I : Instance n) :
    listMass I-listMass (normalizeLoops I)+(closeC I).2≤3*n := by
  have normLe := restrict_mass_le I (fun u a => decide ((a,a)∉I.forbidden u u))
  change listMass (normalizeLoops I)≤listMass I at normLe
  have raw := (closeRawC_spec (normalizeLoops I)).2.2.2.2
  change (closeC I).2≤listMass (normalizeLoops I) at raw
  have input := listMass_bound I
  omega

-- Upper budget for enumerated candidate slots, not a bit-level RAM tariff.
def closureSlotBudget {n : Nat} (I : Instance n) : Nat :=
  3*n+((closeC I).2+1)*((closureMoves n).length+1)

theorem closureSlotBudget_polynomial {n : Nat} (I : Instance n) :
    closureSlotBudget I≤3*n+(3*n+1)*(9*n*n+1) := by
  have bound := (close_spec I).2.2.2.2
  unfold closureSlotBudget
  rw [closureMoves_length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right bound 1)) _

def rejected {n : Nat} (I : Instance n) : Bool := decide (∃u,I.dom u=∅)

theorem rejected_sound {n : Nat} (I : Instance n) (h : rejected I=true) :
    ¬∃c,Models I c := by
  obtain ⟨u,hu⟩ := of_decide_eq_true h
  rintro ⟨c,hc⟩
  simpa only [hu,Finset.not_mem_empty] using hc.1 u

theorem not_rejected_nonempty {n : Nat} (I : Instance n) (h : rejected I=false) :
    ∀u,(I.dom u).Nonempty := by
  intro u
  apply Finset.nonempty_iff_ne_empty.mpr
  intro empty
  have bad : rejected I=true := decide_eq_true ⟨u,empty⟩
  simp only [h,Bool.false_eq_true] at bad

theorem close_rejected_sound {n : Nat} (I : Instance n) (h : rejected (close I)=true) :
    ¬∃c,Models I c := by
  rintro ⟨c,hc⟩
  exact rejected_sound (close I) h ⟨c,((close_spec I).2.1 c).mpr hc⟩

theorem close_endpoint_lists {n : Nat} (I : Instance n) (h : rejected (close I)=false) :
    C65.Geometry17.EndpointLists (shadowGraph (close I)) (encodedState (close I)) :=
  gain_closed_endpoint_lists (close I) (close_spec I).1 (not_rejected_nonempty _ h)

private theorem same_tables_shadow {n : Nat} (I J : Instance n) (tables : I.forbidden=J.forbidden) :
    shadowGraph I=shadowGraph J := by
  cases I
  cases J
  cases tables
  rfl

theorem close_shadow_frozen {n : Nat} (I : Instance n) : shadowGraph (close I)=shadowGraph I :=
  same_tables_shadow _ _ (close_spec I).2.2.2.1

def child {n : Nat} (I : Instance n) (u : Fin n) (a : Color) : Instance n := close (pin I u a)
def shortChild {n : Nat} (I : Instance n) (u : Fin n) (a : Color) : Instance n := close (erase I u a)
def twoChild {n : Nat} (I : Instance n) (u v : Fin n) (a b : Color) : Instance n := close (pin (pin I u a) v b)

theorem child_models {n : Nat} (I : Instance n) (u : Fin n) (a : Color) (c : Fin n → Color) :
    Models (child I u a) c ↔ Models I c ∧ c u=a :=
  ((close_spec _).2.1 c).trans (pin_models I u a c)

theorem shortChild_models {n : Nat} (I : Instance n) (u : Fin n) (a : Color) (c : Fin n → Color) :
    Models (shortChild I u a) c ↔ Models I c ∧ c u≠a :=
  ((close_spec _).2.1 c).trans (erase_models I u a c)

theorem child_shortChild_cover {n : Nat} (I : Instance n) (u : Fin n) (a : Color) (c : Fin n → Color) :
    Models I c ↔ Models (child I u a) c ∨ Models (shortChild I u a) c := by
  rw [child_models,shortChild_models]
  by_cases h : c u=a <;> simp [h]

theorem pin_dom_subset_singleton {n : Nat} (I : Instance n) (u : Fin n) (a : Color) :
    (pin I u a).dom u⊆{a} := by
  intro b hb
  have h : u≠u ∨ b=a := of_decide_eq_true (Finset.mem_filter.mp hb).2
  exact Finset.mem_singleton.mpr (h.resolve_left (not_not_intro rfl))

private theorem nonempty_subset_singleton {A : Finset Color} {a : Color}
    (ha : A.Nonempty) (sub : A⊆{a}) : A={a} := by
  obtain ⟨b,hb⟩ := ha
  have ab : b=a := Finset.mem_singleton.mp (sub hb)
  apply Finset.Subset.antisymm sub
  apply Finset.singleton_subset_iff.mpr
  exact ab ▸ hb

theorem child_source_singleton {n : Nat} (I : Instance n) (u : Fin n) (a : Color)
    (hr : rejected (child I u a)=false) : (child I u a).dom u={a} := by
  exact nonempty_subset_singleton (not_rejected_nonempty _ hr u)
    (((close_spec _).2.2.1 u).trans (pin_dom_subset_singleton I u a))

theorem child_dom_subset {n : Nat} (I : Instance n) (u : Fin n) (a : Color) (v : Fin n) :
    (child I u a).dom v⊆I.dom v :=
  ((close_spec _).2.2.1 v).trans (restrict_dom_subset I _ v)

theorem child_tables {n : Nat} (I : Instance n) (u : Fin n) (a : Color) :
    (child I u a).forbidden=I.forbidden := (close_spec _).2.2.2.1

theorem child_path3_progress {n : Nat} (I : Instance n) (x a b w : Fin n)
    (g0 g1 g2 : Palette) (h0 : StrongWitness (I.forbidden x a) g0)
    (h1 : StrongWitness (I.forbidden a b) g1) (h2 : StrongWitness (I.forbidden b w) g2)
    (ha : (I.dom a).card=2) (hb : (I.dom b).card=2) :
    ∃pinColor,rejected (child I x pinColor)=true ∨ w∉ternarySet (child I x pinColor) := by
  obtain ⟨pinColor,blocked,force⟩ := strong_binary_path3_pin I x a b w g0 g1 g2 h0 h1 h2 ha hb
  refine ⟨pinColor,?_⟩
  by_cases hr : rejected (child I x pinColor)=false
  · right
    have blockedMissing := force (child I x pinColor) (child_dom_subset I x pinColor)
      (fun u v => by rw [child_tables])
      (close_spec _).1 (not_rejected_nonempty _ hr) (child_source_singleton I x pinColor hr)
    intro full
    exact blockedMissing (by simp [(Finset.mem_filter.mp full).2])
  · left
    cases he : rejected (child I x pinColor) <;> simp_all

theorem child_path2_progress {n : Nat} (I : Instance n) (x a w : Fin n)
    (g0 g1 : Palette) (h0 : StrongWitness (I.forbidden x a) g0)
    (h1 : StrongWitness (I.forbidden a w) g1) (ha : (I.dom a).card=2) :
    ∃pinColor,rejected (child I x pinColor)=true ∨ w∉ternarySet (child I x pinColor) := by
  obtain ⟨pinColor,blocked,force⟩ := strong_binary_path2_pin I x a w g0 g1 h0 h1 ha
  refine ⟨pinColor,?_⟩
  by_cases hr : rejected (child I x pinColor)=false
  · right
    have blockedMissing := force (child I x pinColor) (child_dom_subset I x pinColor)
      (fun u v => by rw [child_tables])
      (close_spec _).1 (not_rejected_nonempty _ hr) (child_source_singleton I x pinColor hr)
    intro full
    exact blockedMissing (by simp [(Finset.mem_filter.mp full).2])
  · left
    cases he : rejected (child I x pinColor) <;> simp_all

theorem twoChild_models {n : Nat} (I : Instance n) (x y : Fin n) (s t : Color)
    (c : Fin n → Color) :
    Models (twoChild I x y s t) c ↔ Models I c ∧ c x=s ∧ c y=t := by
  unfold twoChild
  rw [(close_spec _).2.1 c,pin_models,pin_models]
  tauto

theorem twoChild_tables {n : Nat} (I : Instance n) (x y : Fin n) (s t : Color) :
    (twoChild I x y s t).forbidden=I.forbidden := (close_spec _).2.2.2.1

theorem twoChild_dom_subset {n : Nat} (I : Instance n) (x y : Fin n) (s t : Color) (u : Fin n) :
    (twoChild I x y s t).dom u⊆I.dom u :=
  (((close_spec _).2.2.1 u).trans (restrict_dom_subset (pin I x s) _ u)).trans
    (restrict_dom_subset I _ u)

theorem twoChild_sources {n : Nat} (I : Instance n) (x y : Fin n) (s t : Color)
    (hr : rejected (twoChild I x y s t)=false) :
    (twoChild I x y s t).dom x={s} ∧ (twoChild I x y s t).dom y={t} := by
  constructor
  · exact nonempty_subset_singleton (not_rejected_nonempty _ hr x)
      ((((close_spec _).2.2.1 x).trans (restrict_dom_subset (pin I x s) _ x)).trans
        (pin_dom_subset_singleton I x s))
  · exact nonempty_subset_singleton (not_rejected_nonempty _ hr y)
      (((close_spec _).2.2.1 y).trans (pin_dom_subset_singleton (pin I x s) y t))

theorem twoChild_gain_b4_progress {n : Nat} (I : Instance n)
    (g : Fin n → Fin n → Palette) (pref : Preferred I g)
    (x y : Fin n) (h : Palette) (s t : Color) (ht : t≠h s)
    (hr : rejected (twoChild I x y s t)=false) :
    (ternarySet (twoChild I x y s t)).card+(classTargets I g x y h).card≤(ternarySet I).card := by
  have sources := twoChild_sources I x y s t hr
  exact gain_b4_long_measure_drop I (twoChild I x y s t) g pref
    (fun u v => by rw [twoChild_tables]) (twoChild_dom_subset I x y s t)
    (close_spec _).1 (not_rejected_nonempty _ hr) x y h s t sources.1 sources.2 ht

theorem b4_pin_cover {n : Nat} (I : Instance n) (x y : Fin n) (h : Palette)
    (c : Fin n → Color) :
    Models I c ↔ (Models I c ∧ c y=h (c x)) ∨
      ∃st∈unequalPairs h,Models (twoChild I x y st.1 st.2) c := by
  constructor
  · intro hc
    by_cases he : c y=h (c x)
    · exact Or.inl ⟨hc,he⟩
    · exact Or.inr ⟨(c x,c y),(unequalPairs_exact _ _ _).mpr he,
        (twoChild_models I x y (c x) (c y) c).mpr ⟨hc,rfl,rfl⟩⟩
  · rintro (⟨hc,_⟩|⟨st,hst,hc⟩)
    · exact hc
    · exact ((twoChild_models I x y st.1 st.2 c).mp hc).1

end SmallDiameterColoring.D3C65.Gain
