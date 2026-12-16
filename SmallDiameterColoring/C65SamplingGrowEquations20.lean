import SmallDiameterColoring.C65SamplingControl20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SamplingCost19
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem grow_reject_equation20 {n : Nat} (G : EGraph n) (initial current : State n)
    (rows : List (Route n×Nat)) (fuel : Nat) (hr:(reject19 current).1=true) :
    growC19 G initial rows fuel current=(.rejected current,(reject19 current).2+1) := by
  rw [growC19];dsimp only;rw [hr]
  try simp only [eq_self_iff_true,ite_true]

theorem grow_exit_equation20 {n : Nat} (G : EGraph n) (initial current : State n)
    (rows : List (Route n×Nat)) (fuel : Nat) (hr:(reject19 current).1=false) (hx:(exit19 initial current).1=true) :
    growC19 G initial rows fuel current=(.exit current,(reject19 current).2+(exit19 initial current).2+2) := by
  rw [growC19];dsimp only;rw [hr,hx]
  simp only [Bool.false_eq_true,not_false_eq_true,eq_self_iff_true,ite_false,ite_true]

theorem grow_zero_equation20 {n : Nat} (G : EGraph n) (initial current : State n)
    (rows : List (Route n×Nat)) (hr:(reject19 current).1=false) (hx:(exit19 initial current).1=false) :
    growC19 G initial rows 0 current=(.exit current,(reject19 current).2+(exit19 initial current).2+2) := by
  rw [growC19];dsimp only;rw [hr,hx]
  simp only [Bool.false_eq_true,not_false_eq_true,eq_self_iff_true,ite_false,ite_true]

theorem grow_none_equation20 {n : Nat} (G : EGraph n) (initial current : State n)
    (rows : List (Route n×Nat)) (k : Nat) (hr:(reject19 current).1=false) (hx:(exit19 initial current).1=false)
    (choice:(selectRows19 G initial current rows).1=none) :
    growC19 G initial rows (k+1) current=(.exit current,(reject19 current).2+(exit19 initial current).2+
      (selectRows19 G initial current rows).2+3) := by
  rw [growC19];dsimp only;rw [hr,hx,choice]
  simp only [Bool.false_eq_true,not_false_eq_true,eq_self_iff_true,ite_false,ite_true]

theorem grow_some_equation20 {n : Nat} (G : EGraph n) (initial current : State n)
    (rows : List (Route n×Nat)) (k : Nat) (hr:(reject19 current).1=false) (hx:(exit19 initial current).1=false)
    (v : Fin n) (c : Color) (choice:(selectRows19 G initial current rows).1=some (v,c)) :
    growC19 G initial rows (k+1) current=
      (.step current v c (growC19 G initial rows k (shortChild19 G current v c).1).1
        (growC19 G initial rows k (longChild19 G current v c).1).1,
       (reject19 current).2+(exit19 initial current).2+(selectRows19 G initial current rows).2+
        ((shortChild19 G current v c).2+(longChild19 G current v c).2+
          (growC19 G initial rows k (shortChild19 G current v c).1).2+
          (growC19 G initial rows k (longChild19 G current v c).1).2)+6) := by
  rw [growC19];dsimp only;rw [hr,hx,choice]
  simp only [Bool.false_eq_true,not_false_eq_true,eq_self_iff_true,ite_false,ite_true,Nat.add_assoc]

end SmallDiameterColoring.D3C65.SamplingRAM20
