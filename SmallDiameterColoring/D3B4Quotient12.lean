import SmallDiameterColoring.D3B4Deduction12
import SmallDiameterColoring.D3Quotient12

namespace SmallDiameterColoring.D3

open Exec

inductive Variant where
  | routeA | cycleB | routingF | hereditary
  deriving DecidableEq

def AllowsIdentification (v : Variant) : Prop := v=Variant.routeA

theorem no_identification_cycleB : ¬AllowsIdentification .cycleB := by simp [AllowsIdentification]
theorem no_identification_routingF : ¬AllowsIdentification .routingF := by simp [AllowsIdentification]
theorem no_identification_hereditary : ¬AllowsIdentification .hereditary := by simp [AllowsIdentification]

structure VariantState (n : Nat) extends RoutingState n where
  variant : Variant
  ambient_routes : variant=.routeA ∨ variant=.cycleB → routing=ambient
  spanning_routes : variant=.routingF ∨ variant=.hereditary → routing=spanning

structure Lineage (Original Current : Type*) where
  project : Original → Current
  representative : Current → Original
  section_rep : ∀ j, project (representative j)=j

def Lineage.comp {α β γ : Type*} (a : Lineage α β) (b : Lineage β γ) : Lineage α γ where
  project := b.project ∘ a.project
  representative := a.representative ∘ b.representative
  section_rep := by intro j; simp only [Function.comp_apply,a.section_rep,b.section_rep]

theorem representatives_injective {α β : Type*} (a : Lineage α β) :
    Function.Injective a.representative := by
  intro x y h
  have he := congrArg a.project h
  simpa only [a.section_rep] using he

def collapseLineage {α : Type*} [DecidableEq α] (v y : α) (hne : v≠y) : Lineage α (Kept y) where
  project := collapse v y hne
  representative := Subtype.val
  section_rep := collapse_rep v y hne

theorem lineage_expansion_comp {α β γ : Type*} (a : Lineage α β) (b : Lineage β γ)
    (f : γ → Color) : f ∘ (a.comp b).project=(f ∘ b.project) ∘ a.project := rfl

theorem mergeChain_original_representatives {Original Current : Type} (G : SimpleGraph Original)
    (L : Original → Color → Prop) (H : SimpleGraph Current) (M : Current → Color → Prop)
    (q : Original → Current) (hc : MergeChain G L H M q) :
    ∃ a : Lineage Original Current, a.project=q := by
  induction hc with
  | initial => exact ⟨⟨id,id,fun _ => rfl⟩,rfl⟩
  | @identify C _ H M q hc v y hne hn ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a.comp (collapseLineage v y hne),?_⟩
    change collapse v y hne ∘ a.project=collapse v y hne ∘ q
    rw [ha]

theorem b4_full_solution_cover {n : Nat} (G : EGraph n) (s : State n)
    (v y : Fin n) (hne : v≠y) (f : Coloring n) :
    Valid G.graph (sem s) f ↔
      (∃ p∈distinctColorPairs, Valid G.graph (sem (twoChild G s v y p.1 p.2)) f) ∨
      (¬G.graph.Adj v y ∧ ∃ g : Kept y → Color,
        QValid (QuotientGraph (simpleOf G) (collapse v y hne))
          (QuotientLists (collapse v y hne) (sem s)) g ∧
        ∀ u, g (collapse v y hne u)=f u) := by
  constructor
  · intro hf
    by_cases he : f v=f y
    · right
      have hn : ¬G.graph.Adj v y := fun ha => hf.2 v y ha he
      exact ⟨hn,(collapse_colorings_exact (simpleOf G) (sem s) v y hne hn f).mp ⟨hf,he⟩⟩
    · exact Or.inl ((b4_distinct_cover G s v y f).mp ⟨hf,he⟩)
  · rintro (hd | ⟨hn,he⟩)
    · exact ((b4_distinct_cover G s v y f).mpr hd).1
    · exact ((collapse_colorings_exact (simpleOf G) (sem s) v y hne hn f).mpr he).1

theorem b4_surviving_long_threshold {n : Nat} (J G : EGraph n)
    (hJG : RoutingSubgraph J G) (s : State n) (v y : Fin n) (c d : Color)
    (hcd : c≠d) (threshold : Nat) (he : threshold≤b4Count J s v y)
    (hr : reject (twoChild G s v y c d)=false) :
    mu (twoChild G s v y c d)+threshold≤mu s := by
  have h := b4_long_progress J G hJG s v y c d hcd hr
  omega

theorem b4_equal_branch_diameter {n : Nat} (G : EGraph n) (v y : Fin n)
    (hne : v≠y) (hn : ¬G.graph.Adj v y) (hd : DiameterAtMostThree (simpleOf G)) :
    DiameterAtMostThree (QuotientGraph (simpleOf G) (collapse v y hne)) :=
  quotient_diameter_three (simpleOf G) _ (collapse_legal _ v y hne hn)
    (collapse_surjective v y hne) hd

end SmallDiameterColoring.D3
