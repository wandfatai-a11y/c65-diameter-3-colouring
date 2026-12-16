import SmallDiameterColoring.Incidences
import SmallDiameterColoring.Capacity

namespace SmallDiameterColoring
namespace Exec

theorem nodup_length_le_subset {α : Type} [DecidableEq α] (xs ys : List α)
    (hx : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    have hn := List.nodup_cons.mp hx
    have ha := hsub a (by simp)
    have hs : ∀ b ∈ as, b ∈ ys.erase a := by
      intro b hb
      have hba : b ≠ a := by intro he; exact hn.1 (he ▸ hb)
      exact (List.mem_erase_of_ne hba).mpr (hsub b (by simp [hb]))
    have hh := ih (ys.erase a) hn.2 hs
    rw [List.length_erase_of_mem ha] at hh
    have hp := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem lost_list_progress {n : Nat} (s t : State n) (lost : List (Fin n))
    (hd : lost.Nodup) (hr : Restricts (sem t) (sem s))
    (hl : ∀ u ∈ lost, Ternary s u ∧ ¬ Ternary t u) : mu t + lost.length ≤ mu s := by
  have hh : mu t+(List.finRange n).countP (fun u => decide (u ∈ lost)) ≤ mu s := by
    apply count_disjoint
    · intro u hu ht
      exact decide_eq_true (show Ternary s u from fun c => hr u c ((of_decide_eq_true ht : Ternary t u) c))
    · intro u hu hmem
      exact decide_eq_true (hl u (of_decide_eq_true hmem)).1
    · intro u hu h
      exact (hl u (of_decide_eq_true h.2)).2 (of_decide_eq_true h.1)
  have hlen : lost.length ≤ (List.finRange n).countP (fun u => decide (u ∈ lost)) := by
    rw [List.countP_eq_length_filter]
    apply nodup_length_le_subset lost _ hd
    intro u hu
    exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨u,rfl⟩,decide_eq_true hu⟩
  omega

def saturatedAnchors {n : Nat} (anchors : List (Fin n)) (ps : Capacity.Pairs n) (D : Nat) : List (Fin n) :=
  anchors.filter fun z => decide (Capacity.load ps z = D)

def unassignedUseful {n : Nat} (useful : List (Fin n)) (ps : Capacity.Pairs n) : List (Fin n) :=
  useful.filter fun u => decide (u ∉ ps.map Prod.fst)

def assignedUseful {n : Nat} (useful : List (Fin n)) (ps : Capacity.Pairs n) : List (Fin n) :=
  useful.filter fun u => decide (u ∈ ps.map Prod.fst)

theorem useful_partition {n : Nat} (useful : List (Fin n)) (ps : Capacity.Pairs n) :
    (unassignedUseful useful ps).length+(assignedUseful useful ps).length = useful.length := by
  induction useful with
  | nil => rfl
  | cons u us ih =>
    simp only [unassignedUseful,assignedUseful,List.filter_cons] at ih ⊢
    by_cases hu : u ∈ ps.map Prod.fst <;>
      simp only [hu,not_true_eq_false,not_false_eq_true,decide_true,decide_false,
        Bool.false_eq_true,ite_true,ite_false,List.length_cons] <;> omega

theorem useful_dichotomy {n : Nat} (useful : List (Fin n)) (ps : Capacity.Pairs n) (classSize : Nat)
    (hu : classSize ≤ 2*useful.length) :
    classSize ≤ 4*(unassignedUseful useful ps).length ∨
      classSize ≤ 4*(assignedUseful useful ps).length := by
  have hp := useful_partition useful ps
  omega

theorem second_case_assigned {n : Nat} (useful : List (Fin n)) (ps : Capacity.Pairs n) (classSize : Nat)
    (hu : classSize ≤ 2*useful.length) (hnot : 4*(unassignedUseful useful ps).length < classSize) :
    classSize ≤ 4*(assignedUseful useful ps).length := by
  have hp := useful_partition useful ps
  omega

theorem inverse_unassigned_progress {n : Nat} (g : EGraph n) (s : State n) (f guess : Coloring n)
    (r w : Fin n) (origins anchors useful : List (Fin n)) (D : Nat)
    (horig : origins.Nodup) (huse : useful.Nodup)
    (hsub : ∀ u ∈ useful, u ∈ origins)
    (hinc : ∀ u ∈ useful, ∃ z ∈ anchors, Incidence g s r w u z)
    (hf : Valid g.graph (sem s) f) (hcolor : ∀ u ∈ useful, f u = f w)
    (hrcolor : f r = f w)
    (hg : ∀ v ∈ w :: saturatedAnchors anchors
      (Capacity.greedy (fun u z => decide (Incidence g s r w u z)) anchors D origins) D,
      f v = guess v) :
    let ps := Capacity.greedy (fun u z => decide (Incidence g s r w u z)) anchors D origins
    let seeds := w :: saturatedAnchors anchors ps D
    mu (pinChild g s seeds guess)+(unassignedUseful useful ps).length ≤ mu s := by
  dsimp only
  let edge := fun u z => decide (Incidence g s r w u z)
  let ps := Capacity.greedy edge anchors D origins
  let seeds := w :: saturatedAnchors anchors ps D
  change mu (pinChild g s seeds guess)+(unassignedUseful useful ps).length ≤ mu s
  have hv := (pinChild_valid g s seeds guess f).mpr ⟨hf,hg⟩
  apply lost_list_progress s _ _ (huse.filter _) (pinChild_restricts g s seeds guess)
  intro u hu
  have hm := List.mem_filter.mp hu
  have huuse : u ∈ useful := hm.1
  have hun : u ∉ ps.map Prod.fst := of_decide_eq_true hm.2
  obtain ⟨z,hz,hi⟩ := hinc u huuse
  have hs := Capacity.greedy_unassigned_saturated edge anchors origins D horig u z
    (hsub u huuse) hun hz (decide_eq_true hi)
  have hzs : z ∈ seeds := List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hz,decide_eq_true hs⟩)
  obtain ⟨x,hx⟩ := hi.2.2.2.2.2.2
  have huz := anchor_color g s f hf r u z hi.2.2.2.2.2.1 (hrcolor.trans (hcolor u huuse).symm)
  refine ⟨hi.2.1,?_⟩
  exact route_reverse g s _ f (saturate_spec g _).1 hv u w z x hx (hcolor u huuse) huz
    (pinChild_singleton g s seeds guess f hv w (by simp [seeds]))
    (pinChild_singleton g s seeds guess f hv z hzs)

theorem inverse_mu_twelfth {n : Nat} (_g : EGraph n) (s : State n) (t : State n)
    (classSize lost : Nat) (hclass : mu s ≤ 3*classSize) (hmany : classSize ≤ 4*lost)
    (hprogress : mu t+lost ≤ mu s) : mu t+(mu s+11)/12 ≤ mu s := by
  omega

theorem saturated_seed_bound {n : Nat} (edge : Fin n → Fin n → Bool)
    (anchors origins : List (Fin n)) (D measure : Nat)
    (ha : anchors.Nodup) (hd : 0 < D) (ho : origins.length ≤ measure) (w : Fin n) :
    (w :: saturatedAnchors anchors (Capacity.greedy edge anchors D origins) D).length ≤ 1+measure/D := by
  have hh := Capacity.greedy_saturated_bound edge anchors origins D ha
  have hl : (saturatedAnchors anchors (Capacity.greedy edge anchors D origins) D).length =
      Capacity.saturatedCount anchors (Capacity.greedy edge anchors D origins) D :=
    List.countP_eq_length_filter.symm
  have hp : D*(saturatedAnchors anchors (Capacity.greedy edge anchors D origins) D).length ≤ measure := by
    rw [hl]; exact Nat.le_trans hh ho
  have hdiv : (saturatedAnchors anchors (Capacity.greedy edge anchors D origins) D).length ≤ measure/D := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    simpa [Nat.mul_comm] using hp
  simp only [List.length_cons]
  omega

end Exec
end SmallDiameterColoring
