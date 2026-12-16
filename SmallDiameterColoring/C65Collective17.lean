import SmallDiameterColoring.C65Persistence17
import SmallDiameterColoring.C65Survival17

namespace SmallDiameterColoring.D3C65.Collective
open Exec D3
open Survival

def Serves {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) : Prop :=
  (∃a,BinaryPath G s v u a ∧ sem s a c) ∨ Hit3 G s v c u

instance {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) :
    Decidable (Serves G s v c u) := by unfold Serves; infer_instance

theorem target_has_color {n : Nat} (G : EGraph n) (s : State n) (v u : Fin n)
    (available : Dest G s v u ∨ Dest3 G s v u) : ∃c,Serves G s v c u := by
  rcases available with two|three
  · obtain ⟨a,path⟩ := (dest_iff G s v u).mp two
    obtain ⟨c,d,hcd,hpair⟩ := path.2.2.1
    exact ⟨c,Or.inl ⟨a,path,(hpair c).mpr (Or.inl rfl)⟩⟩
  · obtain ⟨a,b,path⟩ := three
    obtain ⟨c,favorable⟩ := favorable_exists s a b path.2.2.2.1 path.2.2.2.2.1
    exact ⟨c,Or.inr ⟨a,b,path,favorable⟩⟩

def hitTargets {n : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (targets : Finset (Fin n)) (c : Color) : Finset (Fin n) :=
  targets.filter (Serves G s v c)

def chooseColor {n : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (targets : Finset (Fin n)) : Color :=
  if (hitTargets G s v targets 0).card≥(hitTargets G s v targets 1).card ∧
      (hitTargets G s v targets 0).card≥(hitTargets G s v targets 2).card then 0
  else if (hitTargets G s v targets 1).card≥(hitTargets G s v targets 2).card then 1 else 2

theorem targets_covered {n : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (targets : Finset (Fin n))
    (available : ∀u∈targets,Dest G s v u ∨ Dest3 G s v u) :
    targets.card≤(hitTargets G s v targets 0).card+(hitTargets G s v targets 1).card+
      (hitTargets G s v targets 2).card := by
  have subset : targets⊆hitTargets G s v targets 0 ∪
      (hitTargets G s v targets 1 ∪ hitTargets G s v targets 2) := by
    intro u hu
    obtain ⟨c,hc⟩ := target_has_color G s v u (available u hu)
    have member : u∈hitTargets G s v targets c := Finset.mem_filter.mpr ⟨hu,hc⟩
    fin_cases c
    · exact Finset.mem_union_left _ member
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ member)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ member)
  have first := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  have rest := Finset.card_union_le (hitTargets G s v targets 1) (hitTargets G s v targets 2)
  omega

theorem chosen_color_covers_third {n : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (targets : Finset (Fin n)) (available : ∀u∈targets,Dest G s v u ∨ Dest3 G s v u) :
    targets.card≤3*(hitTargets G s v targets (chooseColor G s v targets)).card := by
  have cover := targets_covered G s v targets available
  unfold chooseColor
  split
  · rename_i h; omega
  · rename_i h
    split <;> omega

theorem served_target_lost {n : Nat} (G : EGraph n) (s : State n) (v u : Fin n)
    (c : Color) (served : Serves G s v c u) (hr : reject (child G s v c)=false) :
    ¬Ternary (child G s v c) u := by
  rcases served with ⟨a,path,hc⟩|three
  · exact binary_path_ambient_lost G G (fun _ _ h => h) s v u a c path hc hr
  · exact binary3_hit_lost G G (fun _ _ h => h) s v u c three hr

theorem collective_long_progress {n : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (targets : Finset (Fin n)) (full : ∀u∈targets,Ternary s u)
    (available : ∀u∈targets,Dest G s v u ∨ Dest3 G s v u)
    (hr : reject (child G s v (chooseColor G s v targets))=false) :
    mu (child G s v (chooseColor G s v targets))+ceilThird targets.card≤mu s := by
  let c := chooseColor G s v targets
  let hits := hitTargets G s v targets c
  have disjoint : Disjoint (activeSet (child G s v c)) hits := by
    apply Finset.disjoint_left.mpr
    intro u hu hh
    have served := (Finset.mem_filter.mp hh).2
    have lost := served_target_lost G s v u c served hr
    exact lost ((mem_activeVertices _ u).mp (List.mem_toFinset.mp hu))
  have subset : activeSet (child G s v c) ∪ hits ⊆ activeSet s := by
    intro u hu
    rcases Finset.mem_union.mp hu with current|hit
    · exact activeSet_monotone s _ (child_restricts G s v c) current
    · exact List.mem_toFinset.mpr ((mem_activeVertices s u).mpr
        (full u (Finset.mem_filter.mp hit).1))
  have count := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint,activeSet_card,activeSet_card] at count
  have third := (ceilThird_le_iff targets.card hits.card).mpr
    (chosen_color_covers_third G s v targets available)
  exact (Nat.add_le_add_left third _).trans count

theorem collective_branch_contract {n : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (hv : Ternary s v) (targets : Finset (Fin n))
    (full : ∀u∈targets,Ternary s u)
    (available : ∀u∈targets,Dest G s v u ∨ Dest3 G s v u) :
    let c := chooseColor G s v targets
    (∀f,Valid G.graph (sem s) f ↔ Valid G.graph (sem (shortChild G s v c)) f ∨
      Valid G.graph (sem (child G s v c)) f) ∧
    mu (shortChild G s v c)+1≤mu s ∧
    (reject (child G s v c)=false → mu (child G s v c)+ceilThird targets.card≤mu s) := by
  exact ⟨fun f => routing_branch_cover G s v _ f,b2_short_progress G s v _ hv,
    fun hr => collective_long_progress G s v targets full available hr⟩

end SmallDiameterColoring.D3C65.Collective
