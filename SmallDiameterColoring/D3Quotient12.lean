import SmallDiameterColoring.D3Routing12
import Mathlib.Combinatorics.SimpleGraph.Walk

namespace SmallDiameterColoring.D3

open Exec

def simpleOf {n : Nat} (G : EGraph n) : SimpleGraph (Fin n) where
  Adj := G.graph.Adj
  symm := fun _ _ h => G.symm h
  loopless := G.irrefl

def QValid {α : Type*} (G : SimpleGraph α) (L : α → Color → Prop) (f : α → Color) : Prop :=
  (∀ u, L u (f u)) ∧ ∀ u v, G.Adj u v → f u≠f v

theorem simple_valid_iff {n : Nat} (G : EGraph n) (s : State n) (f : Coloring n) :
    QValid (simpleOf G) (sem s) f ↔ Valid G.graph (sem s) f := Iff.rfl

def QuotientGraph {α β : Type*} (G : SimpleGraph α) (q : α → β) : SimpleGraph β where
  Adj i j := i≠j ∧ ∃ u v, q u=i ∧ q v=j ∧ G.Adj u v
  symm := by
    rintro i j ⟨hne,u,v,hu,hv,ha⟩
    exact ⟨Ne.symm hne,v,u,hv,hu,G.symm ha⟩
  loopless := by intro i h; exact h.1 rfl

def QuotientLists {α β : Type*} (q : α → β) (L : α → Color → Prop) : β → Color → Prop :=
  fun j c => ∀ u, q u=j → L u c

def IndependentFibres {α β : Type*} (G : SimpleGraph α) (q : α → β) : Prop :=
  ∀ u v, G.Adj u v → q u≠q v

theorem quotient_valid_iff {α β : Type*} (G : SimpleGraph α) (q : α → β)
    (hi : IndependentFibres G q) (L : α → Color → Prop) (f : β → Color) :
    QValid (QuotientGraph G q) (QuotientLists q L) f ↔ QValid G L (f ∘ q) := by
  constructor
  · rintro ⟨hl,he⟩
    exact ⟨fun u => hl (q u) u rfl,fun u v h => he (q u) (q v)
      ⟨hi u v h,u,v,rfl,rfl,h⟩⟩
  · rintro ⟨hl,he⟩
    constructor
    · intro j u hu
      simpa only [Function.comp_apply,hu] using hl u
    · rintro i j ⟨_,u,v,rfl,rfl,ha⟩
      exact he u v ha

def quotientHom {α β : Type*} (G : SimpleGraph α) (q : α → β)
    (hi : IndependentFibres G q) : G →g QuotientGraph G q where
  toFun := q
  map_rel' := fun h => ⟨hi _ _ h,_,_,rfl,rfl,h⟩

-- Bounded walks express diameter without the disconnected-distance convention.
def DiameterAtMostThree {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ u v, ∃ p : G.Walk u v, p.length≤3

theorem quotient_walk_projection {α β : Type*} (G : SimpleGraph α) (q : α → β)
    (hi : IndependentFibres G q) {u v : α} (p : G.Walk u v) :
    ∃ p' : (QuotientGraph G q).Walk (q u) (q v), p'.length=p.length :=
  ⟨p.map (quotientHom G q hi),SimpleGraph.Walk.length_map _ _⟩

theorem quotient_diameter_three {α β : Type*} (G : SimpleGraph α) (q : α → β)
    (hi : IndependentFibres G q) (hq : Function.Surjective q)
    (hd : DiameterAtMostThree G) : DiameterAtMostThree (QuotientGraph G q) := by
  intro a b
  obtain ⟨u,rfl⟩ := hq a
  obtain ⟨v,rfl⟩ := hq b
  obtain ⟨p,hp⟩ := hd u v
  obtain ⟨p',h⟩ := quotient_walk_projection G q hi p
  exact ⟨p',h.le.trans hp⟩

theorem quotient_lists_comp {α β γ : Type*} (q : α → β) (r : β → γ)
    (L : α → Color → Prop) :
    QuotientLists r (QuotientLists q L)=QuotientLists (r ∘ q) L := by
  funext j c
  apply propext
  constructor
  · intro h u hu
    exact h (q u) hu u rfl
  · intro h a ha u hu
    exact h u (by change r (q u)=j; rw [hu,ha])

theorem independent_fibres_comp {α β γ : Type*} (G : SimpleGraph α)
    (q : α → β) (r : β → γ) (hq : IndependentFibres G q)
    (hr : IndependentFibres (QuotientGraph G q) r) : IndependentFibres G (r ∘ q) := by
  intro u v h
  exact hr (q u) (q v) ⟨hq u v h,u,v,rfl,rfl,h⟩

theorem quotient_graph_comp {α β γ : Type*} (G : SimpleGraph α)
    (q : α → β) (r : β → γ) (hq : IndependentFibres G q) :
    QuotientGraph (QuotientGraph G q) r=QuotientGraph G (r ∘ q) := by
  ext i j
  constructor
  · rintro ⟨hne,a,b,ha,hb,_,u,v,hu,hv,he⟩
    exact ⟨hne,u,v,by change r (q u)=i; rw [hu,ha],by change r (q v)=j; rw [hv,hb],he⟩
  · rintro ⟨hne,u,v,hu,hv,he⟩
    exact ⟨hne,q u,q v,hu,hv,hq u v he,u,v,rfl,rfl,he⟩

theorem successive_identifications_valid {α β γ : Type*} (G : SimpleGraph α)
    (q : α → β) (r : β → γ) (hq : IndependentFibres G q)
    (hr : IndependentFibres (QuotientGraph G q) r) (L : α → Color → Prop) (f : γ → Color) :
    QValid (QuotientGraph (QuotientGraph G q) r) (QuotientLists r (QuotientLists q L)) f ↔
      QValid G L (fun u => f (r (q u))) := by
  rw [quotient_valid_iff _ r hr,quotient_valid_iff _ q hq]
  rfl

abbrev Kept {α : Type*} [DecidableEq α] (y : α) := {u : α // u≠y}

def collapse {α : Type*} [DecidableEq α] (v y : α) (hne : v≠y) (u : α) : Kept y :=
  if h : u=y then ⟨v,hne⟩ else ⟨u,h⟩

theorem collapse_rep {α : Type*} [DecidableEq α] (v y : α) (hne : v≠y) (j : Kept y) :
    collapse v y hne j.val=j := by
  apply Subtype.ext
  simp [collapse,j.property]

theorem collapse_surjective {α : Type*} [DecidableEq α] (v y : α) (hne : v≠y) :
    Function.Surjective (collapse v y hne) := fun j => ⟨j.val,collapse_rep v y hne j⟩

theorem collapse_same {α : Type*} [DecidableEq α] (v y : α) (hne : v≠y) :
    collapse v y hne v=collapse v y hne y := by simp [collapse,hne]

theorem collapse_fibres {α : Type*} [DecidableEq α] (v y : α) (hne : v≠y) (u w : α)
    (h : collapse v y hne u=collapse v y hne w) :
    u=w ∨ (u=v ∧ w=y) ∨ (u=y ∧ w=v) := by
  have hh := congrArg Subtype.val h
  by_cases hu : u=y <;> by_cases hw : w=y <;> simp [collapse,hu,hw] at hh
  · exact Or.inl (hu.trans hw.symm)
  · exact Or.inr (Or.inr ⟨hu,hh.symm⟩)
  · exact Or.inr (Or.inl ⟨hh,hw⟩)
  · exact Or.inl hh

theorem collapse_legal {α : Type*} [DecidableEq α] (G : SimpleGraph (α)) (v y : α)
    (hne : v≠y) (hnot : ¬G.Adj v y) : IndependentFibres G (collapse v y hne) := by
  intro u w ha hq
  rcases collapse_fibres v y hne u w hq with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · subst w; exact G.loopless u ha
  · exact hnot ha
  · exact hnot (G.symm ha)

theorem reconstruct_equal {α : Type*} [DecidableEq α] (v y : α) (hne : v≠y) (f : Kept y → Color) :
    f (collapse v y hne v)=f (collapse v y hne y) := congrArg f (collapse_same v y hne)

theorem descend_reconstruct {α : Type*} [DecidableEq α] (v y : α) (hne : v≠y)
    (f : α → Color) (hf : f v=f y) :
    (fun u => f (collapse v y hne u).val)=f := by
  funext u
  by_cases hu : u=y
  · subst u; simpa [collapse] using hf
  · simp [collapse,hu]

theorem collapse_colorings_exact {α : Type*} [DecidableEq α] (G : SimpleGraph (α))
    (L : α → Color → Prop) (v y : α) (hne : v≠y) (hnot : ¬G.Adj v y)
    (f : α → Color) :
    (QValid G L f ∧ f v=f y) ↔
      ∃ g : Kept y → Color,
        QValid (QuotientGraph G (collapse v y hne)) (QuotientLists (collapse v y hne) L) g ∧
        (∀ u, g (collapse v y hne u)=f u) := by
  constructor
  · rintro ⟨hf,he⟩
    refine ⟨fun j => f j.val,?_,?_⟩
    · apply (quotient_valid_iff G _ (collapse_legal G v y hne hnot) L _).mpr
      simpa only [Function.comp_def,descend_reconstruct v y hne f he] using hf
    · intro u
      exact congrFun (descend_reconstruct v y hne f he) u
  · rintro ⟨g,hg,he⟩
    have h := (quotient_valid_iff G _ (collapse_legal G v y hne hnot) L g).mp hg
    constructor
    · have heq : g ∘ collapse v y hne=f := funext he
      rwa [heq] at h
    · rw [←he v,←he y]
      exact reconstruct_equal v y hne g

instance {n : Nat} (s : State n) (v y : Fin n) (hne : v≠y) (j : Kept y) (c : Color) :
    Decidable (QuotientLists (collapse v y hne) (sem s) j c) := by
  unfold QuotientLists; infer_instance

-- Count the canonical current representatives, never multiplicities of fibres.
def collapsedMeasure {n : Nat} (s : State n) (v y : Fin n) (hne : v≠y) : Nat :=
  (List.finRange n).countP fun u => decide (u≠y ∧
    ∀ c, QuotientLists (collapse v y hne) (sem s) (collapse v y hne u) c)

theorem retained_representatives_nodup {n : Nat} (y : Fin n) :
    ((List.finRange n).filter fun u => decide (u≠y)).Nodup :=
  (finRange_nodup n).filter _

theorem retained_representatives_cover {n : Nat} (y : Fin n) (j : Kept y) :
    j.val∈(List.finRange n).filter (fun u => decide (u≠y)) := by
  simp [List.mem_ofFn,j.property]

theorem collapse_ternary_root {n : Nat} (s : State n) (v y : Fin n) (hne : v≠y)
    (hv : Ternary s v) (hy : Ternary s y) :
    ∀ c, QuotientLists (collapse v y hne) (sem s) (collapse v y hne v) c := by
  intro c u hu
  rcases collapse_fibres v y hne u v hu with he | ⟨he,_⟩ | ⟨he,_⟩
  · exact he ▸ hv c
  · exact he ▸ hv c
  · exact he ▸ hy c

theorem collapse_measure_loss {n : Nat} (s : State n) (v y : Fin n) (hne : v≠y)
    (hy : Ternary s y) : collapsedMeasure s v y hne+1≤mu s := by
  have hb : collapsedMeasure s v y hne+
      (List.finRange n).countP (fun u => decide (u=y))≤mu s := by
    apply count_disjoint
    · intro u _ hu
      obtain ⟨_,ht⟩ := (of_decide_eq_true hu : u≠y ∧ _)
      exact decide_eq_true (fun c => ht c u rfl)
    · intro u _ hu
      have he : u=y := of_decide_eq_true hu
      exact decide_eq_true (he ▸ hy)
    · intro u _ hu
      exact (of_decide_eq_true hu.1 : u≠y ∧ _).1 (of_decide_eq_true hu.2)
  have hp : 0<(List.finRange n).countP (fun u => decide (u=y)) :=
    List.countP_pos_iff.mpr ⟨y,List.mem_ofFn.mpr ⟨y,rfl⟩,by simp⟩
  omega

theorem collapse_lists_away {α : Type*} [DecidableEq α] (L : α → Color → Prop)
    (v y : α) (hne : v≠y) (j : Kept y) (hj : j.val≠v) (c : Color) :
    QuotientLists (collapse v y hne) L j c ↔ L j.val c := by
  constructor
  · intro h; exact h j.val (collapse_rep v y hne j)
  · intro h u hu
    have he := hu.trans (collapse_rep v y hne j).symm
    rcases collapse_fibres v y hne u j.val he with he | ⟨_,he⟩ | ⟨_,he⟩
    · exact he ▸ h
    · exact False.elim (j.property he)
    · exact False.elim (hj he)

-- The index q always maps ORIGINAL vertices to the current representatives.
inductive MergeChain {Original : Type} (G : SimpleGraph Original) (L : Original → Color → Prop) :
    {Current : Type} → SimpleGraph Current → (Current → Color → Prop) → (Original → Current) → Prop
  | initial : MergeChain G L G L id
  | identify {Current : Type} [DecidableEq Current]
      {H : SimpleGraph Current} {M : Current → Color → Prop} {q : Original → Current}
      (previous : MergeChain G L H M q) (v y : Current) (hne : v≠y) (hn : ¬H.Adj v y) :
      MergeChain G L (QuotientGraph H (collapse v y hne))
        (QuotientLists (collapse v y hne) M) (collapse v y hne ∘ q)

theorem mergeChain_colorings_exact {Original Current : Type} (G : SimpleGraph Original)
    (L : Original → Color → Prop) (H : SimpleGraph Current) (M : Current → Color → Prop)
    (q : Original → Current) (hc : MergeChain G L H M q) (f : Current → Color) :
    QValid H M f ↔ QValid G L (f ∘ q) := by
  induction hc with
  | initial => rfl
  | @identify C _ H M q hc v y hne hn ih =>
    rw [quotient_valid_iff H _ (collapse_legal H v y hne hn),ih]
    rfl

theorem mergeChain_surjective {Original Current : Type} (G : SimpleGraph Original)
    (L : Original → Color → Prop) (H : SimpleGraph Current) (M : Current → Color → Prop)
    (q : Original → Current) (hc : MergeChain G L H M q) : Function.Surjective q := by
  induction hc with
  | initial => exact fun u => ⟨u,rfl⟩
  | identify hc v y hne hn ih => exact (collapse_surjective v y hne).comp ih

theorem mergeChain_diameter {Original Current : Type} (G : SimpleGraph Original)
    (L : Original → Color → Prop) (H : SimpleGraph Current) (M : Current → Color → Prop)
    (q : Original → Current) (hc : MergeChain G L H M q)
    (hd : DiameterAtMostThree G) : DiameterAtMostThree H := by
  induction hc with
  | initial => exact hd
  | @identify C _ H M q hc v y hne hn ih =>
    exact quotient_diameter_three H _ (collapse_legal H v y hne hn) (collapse_surjective v y hne) ih

theorem mergeChain_descend {Original Current : Type} (G : SimpleGraph Original)
    (L : Original → Color → Prop) (H : SimpleGraph Current) (M : Current → Color → Prop)
    (q : Original → Current) (hc : MergeChain G L H M q) (f : Original → Color)
    (hf : QValid G L f) (hconstant : ∀ u v, q u=q v → f u=f v) :
    ∃ g : Current → Color, QValid H M g ∧ ∀ u, g (q u)=f u := by
  classical
  have hq := mergeChain_surjective G L H M q hc
  let rep := fun j => Classical.choose (hq j)
  have hrep : ∀ j, q (rep j)=j := fun j => Classical.choose_spec (hq j)
  let g := fun j => f (rep j)
  have he : ∀ u, g (q u)=f u := fun u => hconstant (rep (q u)) u (hrep (q u))
  refine ⟨g,?_,he⟩
  apply (mergeChain_colorings_exact G L H M q hc g).mpr
  have heq : g ∘ q=f := funext he
  rwa [heq]

theorem collapse_lists_of_ternary_removed {α : Type*} [DecidableEq α]
    (L : α → Color → Prop) (v y : α) (hne : v≠y) (hy : ∀ c, L y c)
    (j : Kept y) (c : Color) : QuotientLists (collapse v y hne) L j c ↔ L j.val c := by
  constructor
  · intro h; exact h j.val (collapse_rep v y hne j)
  · intro h u hu
    have he := hu.trans (collapse_rep v y hne j).symm
    rcases collapse_fibres v y hne u j.val he with he | ⟨_,he⟩ | ⟨he,_⟩
    · exact he ▸ h
    · exact False.elim (j.property he)
    · exact he ▸ hy c

noncomputable def ternaryCard {α : Type*} [Fintype α] (L : α → Color → Prop) : Nat := by
  classical
  exact (Finset.univ.filter fun u => ∀ c, L u c).card

theorem collapse_ternary_card_exact {α : Type*} [Fintype α] [DecidableEq α]
    (L : α → Color → Prop) (v y : α) (hne : v≠y) (hy : ∀ c, L y c) :
    ternaryCard (QuotientLists (collapse v y hne) L)+1=ternaryCard L := by
  classical
  let old := Finset.univ.filter fun u => ∀ c, L u c
  let current := Finset.univ.filter fun j : Kept y => ∀ c, QuotientLists (collapse v y hne) L j c
  have he : current.image Subtype.val=old.erase y := by
    ext u
    constructor
    · intro hu
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
      have ht := (Finset.mem_filter.mp hj).2
      exact Finset.mem_erase.mpr ⟨j.property,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun c => (collapse_lists_of_ternary_removed L v y hne hy j c).mp (ht c)⟩⟩
    · intro hu
      obtain ⟨huy,hu⟩ := Finset.mem_erase.mp hu
      refine Finset.mem_image.mpr ⟨⟨u,huy⟩,?_,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun c =>
        (collapse_lists_of_ternary_removed L v y hne hy ⟨u,huy⟩ c).mpr ((Finset.mem_filter.mp hu).2 c)⟩
  have hc : current.card=(old.erase y).card := by
    rw [←he,Finset.card_image_of_injective _ Subtype.val_injective]
  have hm : y∈old := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
  change current.card+1=old.card
  rw [hc]
  exact Finset.card_erase_add_one hm

theorem ternaryCard_sem {n : Nat} (s : State n) : ternaryCard (sem s)=mu s := by
  classical
  calc
    ternaryCard (sem s)=((List.finRange n).filter fun u => decide (Ternary s u)).toFinset.card := by
      unfold ternaryCard
      apply congrArg Finset.card
      ext u
      simp [Ternary,List.mem_ofFn]
    _ = ((List.finRange n).filter fun u => decide (Ternary s u)).length :=
      List.toFinset_card_of_nodup ((finRange_nodup n).filter _)
    _ = mu s := List.countP_eq_length_filter.symm

end SmallDiameterColoring.D3
