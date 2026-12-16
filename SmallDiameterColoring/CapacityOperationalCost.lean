import SmallDiameterColoring.CompositionalCosts
import SmallDiameterColoring.CapacityCost

namespace SmallDiameterColoring
namespace Capacity

def pickMC {n : Nat} (edge : Fin n → Fin n → Costed.Run Bool) (D : Nat) (u : Fin n) (ps : Pairs n) :
    List (Fin n) → Costed.Run (Option (Fin n))
  | [] => (none,1)
  | z::zs =>
    let e := edge u z
    let l := loadC ps z
    if e.1 && decide (l.1<D) then (some z,e.2+l.2+4)
    else let tail := pickMC edge D u ps zs; (tail.1,e.2+l.2+4+tail.2)

theorem pickMC_value {n : Nat} (edge : Fin n → Fin n → Costed.Run Bool)
    (anchors : List (Fin n)) (D : Nat) (u : Fin n) (ps : Pairs n) :
    (pickMC edge D u ps anchors).1 = pick (fun u z => (edge u z).1) anchors D u ps := by
  induction anchors with
  | nil => rfl
  | cons z zs ih =>
    simp only [pickMC,(loadC_spec _ _).1,pick,List.find?_cons]
    cases hh : ((edge u z).1 && decide (load ps z<D)) <;> simp [hh,ih,pick]

theorem pickMC_bound {n : Nat} (edge : Fin n → Fin n → Costed.Run Bool)
    (anchors : List (Fin n)) (D Q : Nat) (hq : ∀ u z, (edge u z).2 ≤ Q) (u : Fin n) (ps : Pairs n) :
    (pickMC edge D u ps anchors).2 ≤ anchors.length*(ps.length+Q+5)+1 := by
  induction anchors with
  | nil => simp [pickMC]
  | cons z zs ih =>
    have he := hq u z
    simp only [pickMC,(loadC_spec _ _).2]
    split <;> simp only [List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

def greedyMC {n : Nat} (edge : Fin n → Fin n → Costed.Run Bool) (anchors : List (Fin n)) (D : Nat) :
    List (Fin n) → Costed.Run (Pairs n)
  | [] => ([],1)
  | u::us =>
    let tail := greedyMC edge anchors D us
    let q := pickMC edge D u tail.1 anchors
    match q.1 with
    | none => (tail.1,tail.2+q.2+1)
    | some z => ((u,z)::tail.1,tail.2+q.2+2)

theorem greedyMC_value {n : Nat} (edge : Fin n → Fin n → Costed.Run Bool)
    (anchors origins : List (Fin n)) (D : Nat) :
    (greedyMC edge anchors D origins).1 = greedy (fun u z => (edge u z).1) anchors D origins := by
  induction origins with
  | nil => rfl
  | cons u us ih =>
    simp only [greedyMC,greedy,pickMC_value,ih]
    cases pick (fun u z => (edge u z).1) anchors D u (greedy (fun u z => (edge u z).1) anchors D us) <;> rfl

theorem greedyMC_bound {n : Nat} (edge : Fin n → Fin n → Costed.Run Bool)
    (anchors origins : List (Fin n)) (D Q B : Nat) (hq : ∀ u z, (edge u z).2 ≤ Q)
    (hb : origins.length ≤ B) :
    (greedyMC edge anchors D origins).2 ≤ origins.length*(anchors.length*(B+Q+5)+3)+1 := by
  induction origins with
  | nil => simp [greedyMC]
  | cons u us ih =>
    have ht : us.length ≤ B := by simp only [List.length_cons] at hb; omega
    have hi := ih ht
    have hl : (greedyMC edge anchors D us).1.length ≤ B := by
      rw [greedyMC_value]
      exact Nat.le_trans (greedy_length _ anchors us D) ht
    have hp := pickMC_bound edge anchors D Q hq u (greedyMC edge anchors D us).1
    have hmul := Nat.mul_le_mul_left anchors.length (show (greedyMC edge anchors D us).1.length+Q+5 ≤ B+Q+5 by omega)
    have hp' : (pickMC edge D u (greedyMC edge anchors D us).1 anchors).2 ≤ anchors.length*(B+Q+5)+1 := by omega
    simp only [greedyMC]
    split <;> simp only [List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

end Capacity

namespace Exec

def originListC {n : Nat} (s : State n) (w : Fin n) : Costed.Run (List (Fin n)) :=
  let vertices := ofFnC (fun v : Fin n => v)
  let result := Costed.filterM (fun u => let t := ternaryC s u; (t.1 && decide (u≠w),t.2+1)) vertices.1
  (result.1,vertices.2+result.2+1)

def anchorListC {n : Nat} (g : EGraph n) (s : State n) (r : Fin n) : Costed.Run (List (Fin n)) :=
  let vertices := ofFnC (fun v : Fin n => v)
  let result := Costed.filterM (fun z =>
    let t := ternaryC s z
    let e := memC (r,z) g.edges
    (t.1 && e.1,t.2+e.2+1)) vertices.1
  (result.1,vertices.2+result.2+1)

theorem originListC_spec {n : Nat} (s : State n) (w : Fin n) :
    (originListC s w).1 = originList s w ∧
      (originListC s w).2 ≤ n*(3*s.length+12)+n+3 := by
  constructor
  · simp [originListC,Costed.filterM_value,ternaryC_result,(ofFnC_spec _).1,originList,List.finRange]
  · have hb := Costed.filterM_bound (fun u => let t := ternaryC s u; (t.1 && decide (u≠w),t.2+1))
      (ofFnC (fun v : Fin n => v)).1 (3*s.length+7) (by
        intro u hu
        have ht := ternaryC_bound s u
        dsimp only
        omega)
    simp only [(ofFnC_spec _).1,List.length_ofFn] at hb
    simp only [originListC,(ofFnC_spec _).2,(ofFnC_spec _).1]
    nlinarith

theorem anchorListC_spec {n : Nat} (g : EGraph n) (s : State n) (r : Fin n) :
    (anchorListC g s r).1 = anchorList g s r ∧
      (anchorListC g s r).2 ≤ n*(3*s.length+g.edges.length+12)+n+3 := by
  constructor
  · simp [anchorListC,Costed.filterM_value,ternaryC_result,memC_result,(ofFnC_spec _).1,anchorList,List.finRange,EGraph.graph]
    congr 1
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
  · have hb := Costed.filterM_bound (fun z =>
      let t := ternaryC s z
      let e := memC (r,z) g.edges
      (t.1 && e.1,t.2+e.2+1)) (ofFnC (fun v : Fin n => v)).1 (3*s.length+g.edges.length+8) (by
        intro z hz
        have ht := ternaryC_bound s z
        have he := memC_bound (r,z) g.edges
        dsimp only
        omega)
    simp only [(ofFnC_spec _).1,List.length_ofFn] at hb
    have heq : 3*s.length+g.edges.length+8+4 = 3*s.length+g.edges.length+12 := by omega
    rw [heq] at hb
    simp only [anchorListC,(ofFnC_spec _).2,(ofFnC_spec _).1]
    omega

-- Incidences are evaluated on demand and their full query cost is added;
-- this does not assume an already materialized matrix of unit-cost answers.
def capacityAssignmentC {n : Nat} (g : EGraph n) (s : State n) (r w : Fin n) (D : Nat) : Costed.Run (Capacity.Pairs n) :=
  let origins := originListC s w
  let anchors := anchorListC g s r
  let result := Capacity.greedyMC (incidenceC g s r w) anchors.1 D origins.1
  (result.1,origins.2+anchors.2+result.2+2)

theorem capacityAssignmentC_value {n : Nat} (g : EGraph n) (s : State n) (r w : Fin n) (D : Nat) :
    (capacityAssignmentC g s r w D).1 = capacityAssignment g s r w D := by
  simp only [capacityAssignmentC,Capacity.greedyMC_value,(originListC_spec _ _).1,(anchorListC_spec _ _ _).1,incidenceC_result]
  rfl

def assignmentBudget (n m e : Nat) : Nat :=
  2*(n*(3*m+e+12)+n+3)+n*(n*(n+(n+1)*(12*m+4*e+50)+5)+3)+3

theorem capacityAssignmentC_bound {n : Nat} (g : EGraph n) (s : State n) (r w : Fin n) (D : Nat) :
    (capacityAssignmentC g s r w D).2 ≤ assignmentBudget n s.length g.edges.length := by
  have ho := originListC_spec s w
  have ha := anchorListC_spec g s r
  have hol : (originListC s w).1.length ≤ n := by rw [ho.1]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hal : (anchorListC g s r).1.length ≤ n := by rw [ha.1]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hg := Capacity.greedyMC_bound (incidenceC g s r w) (anchorListC g s r).1 (originListC s w).1
    D ((n+1)*(12*s.length+4*g.edges.length+50)) n (fun u z => incidenceC_bound g s r w u z) hol
  have horig : (originListC s w).2 ≤ n*(3*s.length+g.edges.length+12)+n+3 := by
    have hx := Nat.mul_le_mul_left n (show 3*s.length+12 ≤ 3*s.length+g.edges.length+12 by omega)
    omega
  have hmul := Nat.mul_le_mul hol (Nat.add_le_add_right (Nat.mul_le_mul_right (n+(n+1)*(12*s.length+4*g.edges.length+50)+5) hal) 3)
  simp only [capacityAssignmentC,assignmentBudget]
  omega

theorem assignmentBudget_mono (n m M e E : Nat) (hm : m ≤ M) (he : e ≤ E) :
    assignmentBudget n m e ≤ assignmentBudget n M E := by
  unfold assignmentBudget
  gcongr

theorem capacityAssignmentC_polynomial {n : Nat} (g : EGraph n) (s : State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) (r w : Fin n) (D : Nat) :
    (capacityAssignmentC g s r w D).2 ≤ assignmentBudget n (3*n) (n*n) :=
  Nat.le_trans (capacityAssignmentC_bound g s r w D) (assignmentBudget_mono n _ _ _ _ hs he)

end Exec
end SmallDiameterColoring
