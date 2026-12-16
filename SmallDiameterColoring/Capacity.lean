import SmallDiameterColoring.Generation

namespace SmallDiameterColoring
namespace Capacity

abbrev Pairs (n : Nat) := List (Fin n × Fin n)

def load {n : Nat} (ps : Pairs n) (z : Fin n) : Nat :=
  ps.countP fun p => decide (p.2 = z)

theorem load_cons {n : Nat} (p : Fin n × Fin n) (ps : Pairs n) (z : Fin n) :
    load (p::ps) z = load ps z + if p.2 = z then 1 else 0 := by
  simp [load,List.countP_cons]

def pick {n : Nat} (edge : Fin n → Fin n → Bool) (anchors : List (Fin n))
    (D : Nat) (u : Fin n) (ps : Pairs n) : Option (Fin n) :=
  anchors.find? fun z => edge u z && decide (load ps z < D)

theorem pick_some {n : Nat} (edge : Fin n → Fin n → Bool) (anchors : List (Fin n))
    (D : Nat) (u z : Fin n) (ps : Pairs n) (h : pick edge anchors D u ps = some z) :
    z ∈ anchors ∧ edge u z = true ∧ load ps z < D := by
  obtain ⟨ht,as,bs,he,hh⟩ := List.find?_eq_some_iff_append.mp h
  have hz : z ∈ anchors := by rw [he]; simp
  have hv : edge u z = true ∧ load ps z < D := by simpa using ht
  exact ⟨hz,hv⟩

theorem pick_none {n : Nat} (edge : Fin n → Fin n → Bool) (anchors : List (Fin n))
    (D : Nat) (u : Fin n) (ps : Pairs n) (h : pick edge anchors D u ps = none) :
    ∀ z ∈ anchors, edge u z = true → D ≤ load ps z := by
  intro z hz he
  have hh := (List.find?_eq_none.mp h) z hz
  simp [he] at hh
  omega

-- Fixed order: origins are processed from right to left. No colors are inputs.
def greedy {n : Nat} (edge : Fin n → Fin n → Bool) (anchors : List (Fin n)) (D : Nat) :
    List (Fin n) → Pairs n
  | [] => []
  | u::us =>
    let ps := greedy edge anchors D us
    match pick edge anchors D u ps with
    | none => ps
    | some z => (u,z)::ps

theorem greedy_length {n : Nat} (edge : Fin n → Fin n → Bool) (anchors origins : List (Fin n))
    (D : Nat) : (greedy edge anchors D origins).length ≤ origins.length := by
  induction origins with
  | nil => simp [greedy]
  | cons u us ih =>
    simp only [greedy]
    split <;> simp_all <;> omega

theorem greedy_source {n : Nat} (edge : Fin n → Fin n → Bool) (anchors origins : List (Fin n))
    (D : Nat) : ∀ p ∈ greedy edge anchors D origins, p.1 ∈ origins := by
  induction origins with
  | nil => simp [greedy]
  | cons u us ih =>
    simp only [greedy]
    split
    · intro p hp; exact List.mem_cons_of_mem u (ih p hp)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · exact List.mem_cons_of_mem u (ih p hp)

theorem greedy_incident {n : Nat} (edge : Fin n → Fin n → Bool) (anchors origins : List (Fin n))
    (D : Nat) : ∀ p ∈ greedy edge anchors D origins, p.2 ∈ anchors ∧ edge p.1 p.2 = true := by
  induction origins with
  | nil => simp [greedy]
  | cons u us ih =>
    simp only [greedy]
    split
    · exact ih
    · rename_i z hz
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · have hh := pick_some edge anchors D u z _ hz; exact ⟨hh.1,hh.2.1⟩
      · exact ih p hp

theorem greedy_nodup {n : Nat} (edge : Fin n → Fin n → Bool) (anchors origins : List (Fin n))
    (D : Nat) (ho : origins.Nodup) : ((greedy edge anchors D origins).map Prod.fst).Nodup := by
  induction origins with
  | nil => simp [greedy]
  | cons u us ih =>
    have hn := List.nodup_cons.mp ho
    have ht := ih hn.2
    simp only [greedy]
    split
    · exact ht
    · simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,ht⟩
      intro hu
      obtain ⟨p,hp,hpu⟩ := List.mem_map.mp hu
      exact hn.1 (hpu ▸ greedy_source edge anchors us D p hp)

theorem greedy_capacity {n : Nat} (edge : Fin n → Fin n → Bool) (anchors origins : List (Fin n))
    (D : Nat) : ∀ z, load (greedy edge anchors D origins) z ≤ D := by
  induction origins with
  | nil => intro z; simp [greedy,load]
  | cons u us ih =>
    simp only [greedy]
    split
    · exact ih
    · rename_i a ha
      intro z
      rw [load_cons]
      have hs := (pick_some edge anchors D u a _ ha).2.2
      by_cases hz : a = z
      · subst z; simp only [ite_true]; omega
      · simp only [hz,ite_false,Nat.add_zero]; exact ih z

theorem greedy_unassigned_saturated {n : Nat} (edge : Fin n → Fin n → Bool)
    (anchors origins : List (Fin n)) (D : Nat) (ho : origins.Nodup)
    (u z : Fin n) (hu : u ∈ origins)
    (hn : u ∉ (greedy edge anchors D origins).map Prod.fst)
    (hz : z ∈ anchors) (he : edge u z = true) : load (greedy edge anchors D origins) z = D := by
  induction origins with
  | nil => simp at hu
  | cons a as ih =>
    have hno := List.nodup_cons.mp ho
    simp only [greedy] at hn ⊢
    cases hp : pick edge anchors D a (greedy edge anchors D as) with
    | none =>
      simp only [hp] at hn ⊢
      rcases List.mem_cons.mp hu with rfl | hu
      · have hlow := pick_none edge anchors D u _ hp z hz he
        have hcap := greedy_capacity edge anchors as D z
        omega
      · exact ih hno.2 hu hn
    | some b =>
      simp only [hp] at hn ⊢
      have htail : u ∉ (greedy edge anchors D as).map Prod.fst := by
        intro hh; apply hn; simp only [List.map_cons,List.mem_cons]; exact Or.inr hh
      have hua : u ≠ a := by intro hh; apply hn; simp [hh]
      have huas : u ∈ as := (List.mem_cons.mp hu).resolve_left hua
      have hs := ih hno.2 huas htail
      have hc := greedy_capacity edge anchors (a::as) D z
      have hh : load (greedy edge anchors D (a::as)) z =
          load (greedy edge anchors D as) z + if b = z then 1 else 0 := by
        simp only [greedy,hp,load_cons]
      rw [hh,hs] at hc
      rw [load_cons,hs]
      change (D + if b = z then 1 else 0) = D
      omega

def sumLoads {n : Nat} (anchors : List (Fin n)) (ps : Pairs n) : Nat :=
  (anchors.map (load ps)).sum

theorem sumLoads_cons {n : Nat} (anchors : List (Fin n)) (p : Fin n × Fin n) (ps : Pairs n) :
    sumLoads anchors (p::ps) = sumLoads anchors ps + anchors.countP (fun z => decide (p.2 = z)) := by
  induction anchors with
  | nil => simp [sumLoads]
  | cons a as ih =>
    simp only [sumLoads,List.map_cons,List.sum_cons] at ih ⊢
    rw [load_cons,List.countP_cons]
    by_cases he : p.2 = a <;> simp_all <;> omega

theorem count_nodup_le_one {α : Type} [DecidableEq α] (xs : List α) (x : α) (h : xs.Nodup) :
    xs.countP (fun y => decide (x = y)) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have hn := List.nodup_cons.mp h
    rw [List.countP_cons]
    by_cases he : x = a
    · subst x
      have hz : as.countP (fun y => decide (a = y)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy hh
        have ha : a = y := of_decide_eq_true hh
        exact hn.1 (ha ▸ hy)
      simp [hz]
    · simp only [he,decide_false,ite_false,Nat.add_zero]
      exact ih hn.2

theorem sumLoads_le {n : Nat} (anchors : List (Fin n)) (ps : Pairs n) (ha : anchors.Nodup) :
    sumLoads anchors ps ≤ ps.length := by
  induction ps with
  | nil =>
    induction anchors with
    | nil => simp [sumLoads]
    | cons z zs ih =>
      have hh := ih (List.nodup_cons.mp ha).2
      simpa [sumLoads,load] using hh
  | cons p ps ih =>
    rw [sumLoads_cons]
    have hc := count_nodup_le_one anchors p.2 ha
    simp only [List.length_cons]
    omega

def saturatedCount {n : Nat} (anchors : List (Fin n)) (ps : Pairs n) (D : Nat) : Nat :=
  anchors.countP fun z => decide (load ps z = D)

theorem saturated_weight {n : Nat} (anchors : List (Fin n)) (ps : Pairs n) (D : Nat) :
    D*saturatedCount anchors ps D ≤ sumLoads anchors ps := by
  induction anchors with
  | nil => simp [saturatedCount,sumLoads]
  | cons z zs ih =>
    simp only [saturatedCount,List.countP_cons,sumLoads,List.map_cons,List.sum_cons] at ih ⊢
    by_cases he : load ps z = D
    · simp only [he,decide_true,ite_true,Nat.mul_add,Nat.mul_one]; omega
    · simp only [he,decide_false,Bool.false_eq_true,ite_false,Nat.add_zero]; omega

theorem greedy_saturated_bound {n : Nat} (edge : Fin n → Fin n → Bool)
    (anchors origins : List (Fin n)) (D : Nat) (ha : anchors.Nodup) :
    D*saturatedCount anchors (greedy edge anchors D origins) D ≤ origins.length := by
  exact Nat.le_trans (saturated_weight anchors _ D)
    (Nat.le_trans (sumLoads_le anchors _ ha) (greedy_length edge anchors origins D))

end Capacity
end SmallDiameterColoring
