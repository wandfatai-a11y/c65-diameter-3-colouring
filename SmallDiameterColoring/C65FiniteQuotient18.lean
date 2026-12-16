import SmallDiameterColoring.D3B4Quotient12
import Mathlib.Logic.Equiv.Fin.Basic

namespace SmallDiameterColoring.D3C65.FiniteQuotient18
open Exec D3

def keptIndex18 {k : Nat} (y : Fin (k+1)) (j : Kept y) : Fin k :=
  match h : finSuccEquiv' y j.val with
  | some i => i
  | none => False.elim (j.property ((finSuccEquiv'_eq_none.mp h).symm))

/-- Computable renumbering; no classical inverse or choice is used. -/
def keptEquiv18 {k : Nat} (y : Fin (k+1)) : Fin k ≃ Kept y where
  toFun i := ⟨y.succAbove i, Fin.succAbove_ne y i⟩
  invFun := keptIndex18 y
  left_inv i := by
    unfold keptIndex18
    split
    · rename_i j h
      exact Option.some.inj (h.symm.trans (finSuccEquiv'_succAbove y i))
    · rename_i h
      have bad := h.symm.trans (finSuccEquiv'_succAbove y i)
      contradiction

  right_inv j := by
    apply Subtype.ext
    unfold keptIndex18
    split
    · rename_i i h
      exact (finSuccEquiv'_eq_some.mp h).symm
    · rename_i h
      exact False.elim (j.property ((finSuccEquiv'_eq_none.mp h).symm))

def owner18 {k : Nat} (v y : Fin (k+1)) (hne : v≠y) (u : Fin (k+1)) : Fin k :=
  (keptEquiv18 y).symm (collapse v y hne u)

theorem owner_surjective18 {k : Nat} (v y : Fin (k+1)) (hne : v≠y) :
    Function.Surjective (owner18 v y hne) :=
  (keptEquiv18 y).symm.surjective.comp (collapse_surjective v y hne)

theorem owner_equal18 {k : Nat} (v y : Fin (k+1)) (hne : v≠y) :
    owner18 v y hne v=owner18 v y hne y :=
  congrArg (keptEquiv18 y).symm (collapse_same v y hne)

def adjacency18 {k : Nat} (G : EGraph (k+1)) (v y : Fin (k+1)) (hne : v≠y)
    (i j : Fin k) : Prop :=
  i≠j ∧ ∃u w, owner18 v y hne u=i ∧ owner18 v y hne w=j ∧ G.graph.Adj u w

instance {k : Nat} (G : EGraph (k+1)) (v y : Fin (k+1)) (hne : v≠y) (i j : Fin k) :
    Decidable (adjacency18 G v y hne i j) := by unfold adjacency18; infer_instance

def quotientEdges18 {k : Nat} (G : EGraph (k+1)) (v y : Fin (k+1)) (hne : v≠y) :
    List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun i =>
    ((List.finRange k).filter fun j => decide (adjacency18 G v y hne i j)).map fun j => (i,j)

theorem edges_member18 {k : Nat} (G : EGraph (k+1)) (v y : Fin (k+1)) (hne : v≠y) (i j : Fin k) :
    (i,j)∈quotientEdges18 G v y hne ↔ adjacency18 G v y hne i j := by
  simp [quotientEdges18,List.mem_flatMap,List.mem_ofFn]

def quotientGraph18 {k : Nat} (G : EGraph (k+1)) (v y : Fin (k+1)) (hne : v≠y) : EGraph k where
  edges := quotientEdges18 G v y hne
  symm := by
    intro i j h
    obtain ⟨different,u,w,hu,hw,edge⟩ := (edges_member18 G v y hne i j).mp h
    exact (edges_member18 G v y hne j i).mpr ⟨different.symm,w,u,hw,hu,G.symm edge⟩
  irrefl := by
    intro i h
    exact ((edges_member18 G v y hne i i).mp h).1 rfl

def quotientList18 {k : Nat} (s : State (k+1)) (v y : Fin (k+1)) (hne : v≠y)
    (i : Fin k) (c : Color) : Prop := ∀u, owner18 v y hne u=i → sem s u c

instance {k : Nat} (s : State (k+1)) (v y : Fin (k+1)) (hne : v≠y) (i : Fin k) (c : Color) :
    Decidable (quotientList18 s v y hne i c) := by unfold quotientList18; infer_instance

def quotientState18 {k : Nat} (s : State (k+1)) (v y : Fin (k+1)) (hne : v≠y) : State k :=
  encode fun i c => decide (quotientList18 s v y hne i c)

theorem quotient_sem18 {k : Nat} (s : State (k+1)) (v y : Fin (k+1)) (hne : v≠y) (i : Fin k) (c : Color) :
    sem (quotientState18 s v y hne) i c ↔ quotientList18 s v y hne i c := by
  simp only [quotientState18,encode_sem,decide_eq_true_eq]

theorem quotient_graph_eq18 {k : Nat} (G : EGraph (k+1)) (v y : Fin (k+1)) (hne : v≠y) :
    simpleOf (quotientGraph18 G v y hne)=QuotientGraph (simpleOf G) (owner18 v y hne) := by
  ext i j
  exact edges_member18 G v y hne i j

theorem quotient_lists_eq18 {k : Nat} (s : State (k+1)) (v y : Fin (k+1)) (hne : v≠y) :
    sem (quotientState18 s v y hne)=QuotientLists (owner18 v y hne) (sem s) := by
  funext i c
  exact propext (quotient_sem18 s v y hne i c)

theorem owner_legal18 {k : Nat} (G : EGraph (k+1)) (v y : Fin (k+1)) (hne : v≠y)
    (hn : ¬G.graph.Adj v y) : IndependentFibres (simpleOf G) (owner18 v y hne) := by
  intro u w edge eq
  exact collapse_legal (simpleOf G) v y hne hn u w edge ((keptEquiv18 y).symm.injective eq)

theorem quotient_valid18 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (v y : Fin (k+1)) (hne : v≠y) (hn : ¬G.graph.Adj v y) (f : Coloring k) :
    Valid (quotientGraph18 G v y hne).graph (sem (quotientState18 s v y hne)) f ↔
      Valid G.graph (sem s) (f ∘ owner18 v y hne) := by
  change QValid (simpleOf (quotientGraph18 G v y hne)) (sem (quotientState18 s v y hne)) f ↔ _
  rw [quotient_graph_eq18,quotient_lists_eq18]
  exact quotient_valid_iff (simpleOf G) _ (owner_legal18 G v y hne hn) (sem s) f

theorem quotient_diameter18 {k : Nat} (G : EGraph (k+1)) (v y : Fin (k+1)) (hne : v≠y)
    (hn : ¬G.graph.Adj v y) (hd : DiameterAtMostThree (simpleOf G)) :
    DiameterAtMostThree (simpleOf (quotientGraph18 G v y hne)) := by
  rw [quotient_graph_eq18]
  exact quotient_diameter_three (simpleOf G) _ (owner_legal18 G v y hne hn)
    (owner_surjective18 v y hne) hd

theorem quotient_colorings_exact18 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (v y : Fin (k+1)) (hne : v≠y) (hn : ¬G.graph.Adj v y) (f : Coloring (k+1)) :
    (∃g, Valid (quotientGraph18 G v y hne).graph (sem (quotientState18 s v y hne)) g ∧
      ∀u, g (owner18 v y hne u)=f u) ↔ Valid G.graph (sem s) f ∧ f v=f y := by
  constructor
  · rintro ⟨g,valid,expansion⟩
    have old := (quotient_valid18 G s v y hne hn g).mp valid
    have eq : g ∘ owner18 v y hne=f := funext expansion
    rw [eq] at old
    exact ⟨old,(expansion v).symm.trans ((congrArg g (owner_equal18 v y hne)).trans (expansion y))⟩
  · intro valid
    obtain ⟨g,hg,expansion⟩ := (collapse_colorings_exact (simpleOf G) (sem s) v y hne hn f).mp valid
    let h : Coloring k := fun i => g (keptEquiv18 y i)
    have expands : ∀u,h (owner18 v y hne u)=f u := by
      intro u
      simpa only [h,owner18,Equiv.apply_symm_apply] using expansion u
    refine ⟨h,(quotient_valid18 G s v y hne hn h).mpr ?_,expands⟩
    have eq : h ∘ owner18 v y hne=f := funext expands
    rw [eq]
    exact valid.1

theorem quotient_sem_kept18 {k : Nat} (s : State (k+1)) (v y : Fin (k+1)) (hne : v≠y)
    (i : Fin k) (c : Color) : sem (quotientState18 s v y hne) i c ↔
      QuotientLists (collapse v y hne) (sem s) (keptEquiv18 y i) c := by
  rw [quotient_sem18]
  constructor
  · intro h u hu
    apply h u
    change (keptEquiv18 y).symm (collapse v y hne u)=i
    rw [hu,Equiv.symm_apply_apply]
  · intro h u hu
    apply h u
    change (keptEquiv18 y).symm (collapse v y hne u)=i at hu
    exact (keptEquiv18 y).symm_apply_eq.mp hu

theorem quotient_measure_exact18 {k : Nat} (s : State (k+1)) (v y : Fin (k+1)) (hne : v≠y)
    (hy : Ternary s y) : mu (quotientState18 s v y hne)+1=mu s := by
  classical
  have count : ternaryCard (sem (quotientState18 s v y hne))=
      ternaryCard (QuotientLists (collapse v y hne) (sem s)) := by
    unfold ternaryCard
    apply Finset.card_bij (fun i _ => keptEquiv18 y i)
    · intro i hi
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      intro c
      exact (quotient_sem_kept18 s v y hne i c).mp (hi c)
    · intro i hi j hj eq
      exact (keptEquiv18 y).injective eq
    · intro j hj
      refine ⟨(keptEquiv18 y).symm j,?_,(keptEquiv18 y).apply_symm_apply j⟩
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
      intro c
      apply (quotient_sem_kept18 s v y hne _ c).mpr
      simpa only [Equiv.apply_symm_apply] using hj c
  have old := collapse_ternary_card_exact (sem s) v y hne hy
  rw [←count,ternaryCard_sem,ternaryCard_sem] at old
  exact old

end SmallDiameterColoring.D3C65.FiniteQuotient18
