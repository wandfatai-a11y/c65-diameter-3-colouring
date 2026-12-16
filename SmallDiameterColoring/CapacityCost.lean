import SmallDiameterColoring.Capacity

namespace SmallDiameterColoring
namespace Capacity

-- edge is a materialized Boolean incidence-matrix query, charged one unit.
-- Constructing that matrix from a graph has to be accounted for separately.
def loadC {n : Nat} (ps : Pairs n) (z : Fin n) : Nat × Nat :=
  match ps with
  | [] => (0,1)
  | p::qs => let r := loadC qs z; (r.1+(if p.2 = z then 1 else 0),r.2+1)

theorem loadC_spec {n : Nat} (ps : Pairs n) (z : Fin n) :
    (loadC ps z).1 = load ps z ∧ (loadC ps z).2 = ps.length+1 := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih => simp [loadC,load_cons,ih.1,ih.2]

def pickC {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat) (u : Fin n) (ps : Pairs n) :
    List (Fin n) → Option (Fin n) × Nat
  | [] => (none,1)
  | z::zs =>
    let l := loadC ps z
    if edge u z && decide (l.1 < D) then (some z,l.2+2) else
      let r := pickC edge D u ps zs
      (r.1,l.2+2+r.2)

theorem pickC_result {n : Nat} (edge : Fin n → Fin n → Bool) (anchors : List (Fin n))
    (D : Nat) (u : Fin n) (ps : Pairs n) : (pickC edge D u ps anchors).1 = pick edge anchors D u ps := by
  induction anchors with
  | nil => rfl
  | cons z zs ih =>
    simp only [pickC,(loadC_spec _ _).1,pick,List.find?_cons]
    cases hh : (edge u z && decide (load ps z < D)) <;> simp [hh] at ih ⊢
    exact ih

theorem pickC_bound {n : Nat} (edge : Fin n → Fin n → Bool) (anchors : List (Fin n))
    (D : Nat) (u : Fin n) (ps : Pairs n) :
    (pickC edge D u ps anchors).2 ≤ anchors.length*(ps.length+3)+1 := by
  induction anchors with
  | nil => simp [pickC]
  | cons z zs ih =>
    simp only [pickC,(loadC_spec _ _).2,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> omega

def greedyC {n : Nat} (edge : Fin n → Fin n → Bool) (anchors : List (Fin n)) (D : Nat) :
    List (Fin n) → Pairs n × Nat
  | [] => ([],1)
  | u::us =>
    let r := greedyC edge anchors D us
    let p := pickC edge D u r.1 anchors
    match p.1 with
    | none => (r.1,r.2+p.2+1)
    | some z => ((u,z)::r.1,r.2+p.2+2)

theorem greedyC_result {n : Nat} (edge : Fin n → Fin n → Bool) (anchors origins : List (Fin n))
    (D : Nat) : (greedyC edge anchors D origins).1 = greedy edge anchors D origins := by
  induction origins with
  | nil => rfl
  | cons u us ih =>
    simp only [greedyC,greedy]
    simp only [pickC_result,ih]
    cases hp : pick edge anchors D u (greedy edge anchors D us) <;> rfl

theorem greedyC_bound {n : Nat} (edge : Fin n → Fin n → Bool) (anchors origins : List (Fin n))
    (D B : Nat) (hb : origins.length ≤ B) :
    (greedyC edge anchors D origins).2 ≤ origins.length*(anchors.length*(B+3)+3)+1 := by
  induction origins with
  | nil => simp [greedyC]
  | cons u us ih =>
    have ht : us.length ≤ B := by simp only [List.length_cons] at hb; omega
    have hi := ih ht
    have hl : (greedyC edge anchors D us).1.length ≤ B := by
      rw [greedyC_result]
      exact Nat.le_trans (greedy_length edge anchors us D) ht
    have hp := pickC_bound edge anchors D u (greedyC edge anchors D us).1
    have hm := Nat.mul_le_mul_left anchors.length (show (greedyC edge anchors D us).1.length+3 ≤ B+3 by omega)
    have hpb : (pickC edge D u (greedyC edge anchors D us).1 anchors).2 ≤ anchors.length*(B+3)+1 := by omega
    simp only [greedyC]
    split <;> simp only [List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

theorem greedyC_polynomial {n : Nat} (edge : Fin n → Fin n → Bool) (anchors origins : List (Fin n))
    (D N : Nat) (ha : anchors.length ≤ N) (ho : origins.length ≤ N) :
    (greedyC edge anchors D origins).2 ≤ N*(N*(N+3)+3)+1 := by
  have hh := greedyC_bound edge anchors origins D N ho
  have hm := Nat.mul_le_mul ho
    (Nat.add_le_add_right (Nat.mul_le_mul_right (N+3) ha) 3)
  omega

end Capacity
end SmallDiameterColoring
