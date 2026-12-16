import SmallDiameterColoring.ArticleInterface
import Mathlib.Tactic

namespace SmallDiameterColoring
namespace Exec

def ternaryC {n : Nat} (s : State n) (v : Fin n) : Bool × Nat :=
  let a := memC (v,(0 : Color)) s
  let b := memC (v,(1 : Color)) s
  let c := memC (v,(2 : Color)) s
  (a.1 && b.1 && c.1,a.2+b.2+c.2+3)

theorem ternaryC_result {n : Nat} (s : State n) (v : Fin n) :
    (ternaryC s v).1 = decide (Ternary s v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ternaryC,memC_result,Bool.and_eq_true,decide_eq_true_eq,Ternary,sem,forall_colors]
  tauto

theorem ternaryC_bound {n : Nat} (s : State n) (v : Fin n) :
    (ternaryC s v).2 ≤ 3*s.length+6 := by
  have ha := memC_bound (v,(0 : Color)) s
  have hb := memC_bound (v,(1 : Color)) s
  have hc := memC_bound (v,(2 : Color)) s
  simp only [ternaryC]
  omega

def routeC {n : Nat} (g : EGraph n) (s : State n) (u w z x : Fin n) : Bool × Nat :=
  let t := ternaryC s x
  let a := memC (x,u) g.edges
  let b := memC (x,w) g.edges
  let c := memC (z,x) g.edges
  (t.1 && a.1 && b.1 && (decide (x=z) || c.1),t.2+a.2+b.2+c.2+7)

theorem routeC_result {n : Nat} (g : EGraph n) (s : State n) (u w z x : Fin n) :
    (routeC g s u w z x).1 = decide (Route g s u w z x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [routeC,ternaryC_result,memC_result,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,Route,EGraph.graph]
  tauto

theorem routeC_bound {n : Nat} (g : EGraph n) (s : State n) (u w z x : Fin n) :
    (routeC g s u w z x).2+1 ≤ 3*s.length+3*g.edges.length+20 := by
  have ht := ternaryC_bound s x
  have ha := memC_bound (x,u) g.edges
  have hb := memC_bound (x,w) g.edges
  have hc := memC_bound (z,x) g.edges
  simp only [routeC]
  omega

def routeScanC {n : Nat} (g : EGraph n) (s : State n) (u w z : Fin n) :
    List (Fin n) → Bool × Nat
  | [] => (false,1)
  | x::xs =>
    let test := routeC g s u w z x
    if test.1 then (true,test.2+1)
    else let tail := routeScanC g s u w z xs; (tail.1,test.2+1+tail.2)

theorem routeScanC_result {n : Nat} (g : EGraph n) (s : State n) (u w z : Fin n) (xs : List (Fin n)) :
    (routeScanC g s u w z xs).1 = xs.any (fun x => decide (Route g s u w z x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [routeScanC]
    split <;> rename_i he <;> simp [List.any_cons,← routeC_result,he,ih]

theorem routeScanC_bound {n : Nat} (g : EGraph n) (s : State n) (u w z : Fin n) (xs : List (Fin n)) :
    (routeScanC g s u w z xs).2 ≤ xs.length*(3*s.length+3*g.edges.length+20)+1 := by
  induction xs with
  | nil => simp [routeScanC]
  | cons x xs ih =>
    have ht := routeC_bound g s u w z x
    simp only [routeScanC]
    split <;> simp only [List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

def incidenceC {n : Nat} (g : EGraph n) (s : State n) (r w u z : Fin n) : Bool × Nat :=
  let a := ternaryC s u
  let b := ternaryC s w
  let c := ternaryC s r
  let d := ternaryC s z
  let e := memC (r,z) g.edges
  let vertices := ofFnC (fun v : Fin n => v)
  let paths := routeScanC g s u w z vertices.1
  (decide (u≠w) && a.1 && b.1 && c.1 && d.1 && e.1 && paths.1,
    a.2+b.2+c.2+d.2+e.2+vertices.2+paths.2+10)

theorem incidenceC_result {n : Nat} (g : EGraph n) (s : State n) (r w u z : Fin n) :
    (incidenceC g s r w u z).1 = decide (Incidence g s r w u z) := by
  apply Bool.eq_iff_iff.mpr
  simp [incidenceC,ternaryC_result,memC_result,(ofFnC_spec _).1,routeScanC_result,
    List.any_eq_true,List.mem_ofFn,Incidence,EGraph.graph,and_assoc]

theorem incidenceC_bound {n : Nat} (g : EGraph n) (s : State n) (r w u z : Fin n) :
    (incidenceC g s r w u z).2 ≤ (n+1)*(12*s.length+4*g.edges.length+50) := by
  have ha := ternaryC_bound s u
  have hb := ternaryC_bound s w
  have hc := ternaryC_bound s r
  have hd := ternaryC_bound s z
  have he := memC_bound (r,z) g.edges
  have hp := routeScanC_bound g s u w z (List.finRange n)
  rw [List.length_finRange] at hp
  simp only [List.finRange] at hp
  have hmul := Nat.mul_le_mul_left n
    (show 3*s.length+3*g.edges.length+21 ≤ 12*s.length+4*g.edges.length+50 by omega)
  have hexp : n*(3*s.length+3*g.edges.length+21) = n*(3*s.length+3*g.edges.length+20)+n := by ring
  rw [hexp] at hmul
  simp only [incidenceC,(ofFnC_spec _).1,(ofFnC_spec _).2,Nat.add_mul,Nat.one_mul]
  omega

theorem incidenceC_polynomial {n : Nat} (g : EGraph n) (s : State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) (r w u z : Fin n) :
    (incidenceC g s r w u z).2 ≤ (n+1)*(36*n+4*n*n+50) := by
  apply Nat.le_trans (incidenceC_bound g s r w u z)
  apply Nat.mul_le_mul_left
  nlinarith

end Exec
end SmallDiameterColoring
