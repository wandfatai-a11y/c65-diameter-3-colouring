import SmallDiameterColoring.C65IntegerArithmetic19
import SmallDiameterColoring.OperationalRules09

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec SIM14

def eq19 (a b : Nat) : Costed.Run Bool := (decide (a=b),4+scalarCost .eq a b)
def indexBits19 (n m : Nat) : Nat := n+m+4
def pairFee19 (n m : Nat) : Nat := 2*(4+bitTariff19 (indexBits19 n m))+5

theorem size_linear19 (a : Nat) : a.size≤a+1 := size_power_bound19 (Nat.lt_two_pow_self.le)

theorem eq_bound19 {a b B : Nat} (ha : a.size≤B) (hb : b.size≤B) (hB : 1≤B) :
    (eq19 a b).2≤4+bitTariff19 B := by
  have out : (evalOp .eq a b).size≤B := by by_cases h : a=b <;> simp [evalOp,h] <;> omega
  exact Nat.add_le_add_left (scalar_size_bound19 .eq a b B ha hb out) 4

def le19 (a b : Nat) : Costed.Run Bool := (decide (a≤b),4+scalarCost .le a b)

theorem le_bound19 {a b B : Nat} (ha : a.size≤B) (hb : b.size≤B) (hB : 1≤B) :
    (le19 a b).2≤4+bitTariff19 B := by
  have out : (evalOp .le a b).size≤B := by by_cases h : a≤b <;> simp [evalOp,h] <;> omega
  exact Nat.add_le_add_left (scalar_size_bound19 .le a b B ha hb out) 4

theorem lt_bound19 {a b B : Nat} (ha : a.size≤B) (hb : b.size≤B) (hB : 1≤B) :
    (lt19 a b).2≤4+bitTariff19 B := by
  have out : (evalOp .lt a b).size≤B := by by_cases h : a<b <;> simp [evalOp,h] <;> omega
  have bound := scalar_size_bound19 .lt a b B ha hb out
  dsimp only [lt19,natOp19]
  omega

def pairEq19 {n m : Nat} (a b : Fin n × Fin m) : Costed.Run Bool :=
  let x := eq19 a.1.val b.1.val
  let y := eq19 a.2.val b.2.val
  (x.1 && y.1,x.2+y.2+5)

theorem pair_eq_value19 {n m : Nat} (a b : Fin n × Fin m) :
    (pairEq19 a b).1=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  simp [pairEq19,eq19,Prod.ext_iff,Fin.ext_iff]

theorem pair_eq_bound19 {n m : Nat} (a b : Fin n × Fin m) : (pairEq19 a b).2≤pairFee19 n m := by
  have s1 : a.1.val.size≤ indexBits19 n m := (size_linear19 _).trans (by have:=a.1.isLt; unfold indexBits19; omega)
  have s2 : b.1.val.size≤ indexBits19 n m := (size_linear19 _).trans (by have:=b.1.isLt; unfold indexBits19; omega)
  have s3 : a.2.val.size≤ indexBits19 n m := (size_linear19 _).trans (by have:=a.2.isLt; unfold indexBits19; omega)
  have s4 : b.2.val.size≤ indexBits19 n m := (size_linear19 _).trans (by have:=b.2.isLt; unfold indexBits19; omega)
  have positive : 1≤ indexBits19 n m := by unfold indexBits19; omega
  have first := eq_bound19 s1 s2 positive
  have second := eq_bound19 s3 s4 positive
  unfold pairEq19 pairFee19
  dsimp only
  omega

def pairMem19 {n m : Nat} (query : Fin n × Fin m) : List (Fin n × Fin m) → Costed.Run Bool
  | [] => (false,1)
  | x::xs =>
    let test := pairEq19 query x
    if test.1 then (true,test.2+2) else
      let tail := pairMem19 query xs
      (tail.1,test.2+tail.2+2)

theorem pair_mem_value19 {n m : Nat} (query : Fin n × Fin m) (xs : List (Fin n × Fin m)) :
    (pairMem19 query xs).1=decide (query∈xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [pairMem19,pair_eq_value19,ih]; by_cases h : query=x <;> simp [h]

theorem pair_mem_bound19 {n m : Nat} (query : Fin n × Fin m) (xs : List (Fin n × Fin m)) :
    (pairMem19 query xs).2≤xs.length*(pairFee19 n m+2)+1 := by
  induction xs with
  | nil => simp [pairMem19]
  | cons x xs ih =>
    have test := pair_eq_bound19 query x
    simp only [pairMem19,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> omega

def ternary19 {n : Nat} (s : State n) (v : Fin n) : Costed.Run Bool :=
  let a := pairMem19 (v,(0:Color)) s
  let b := pairMem19 (v,(1:Color)) s
  let c := pairMem19 (v,(2:Color)) s
  (a.1 && b.1 && c.1,a.2+b.2+c.2+3)

theorem ternary_value19 {n : Nat} (s : State n) (v : Fin n) :
    (ternary19 s v).1=decide (Ternary s v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ternary19,pair_mem_value19,Bool.and_eq_true,decide_eq_true_eq,Ternary,sem,forall_colors]
  tauto

def ternaryBudget19 (n L : Nat) : Nat := 3*L*(pairFee19 n 3+2)+6

theorem ternary_bound19 {n : Nat} (s : State n) (v : Fin n) :
    (ternary19 s v).2≤ternaryBudget19 n s.length := by
  have a := pair_mem_bound19 (v,(0:Color)) s
  have b := pair_mem_bound19 (v,(1:Color)) s
  have c := pair_mem_bound19 (v,(2:Color)) s
  unfold ternary19 ternaryBudget19
  nlinarith

def any19 (f : α → Costed.Run Bool) : List α → Costed.Run Bool
  | [] => (false,1)
  | x::xs =>
    let test := f x
    if test.1 then (true,test.2+2) else
      let tail := any19 f xs
      (tail.1,test.2+tail.2+2)

theorem any_value19 (f : α → Costed.Run Bool) (xs : List α) :
    (any19 f xs).1=xs.any (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [any19,List.any_cons]; cases h : (f x).1 <;> simp [h,ih]

theorem any_bound19 (f : α → Costed.Run Bool) (xs : List α) (B : Nat)
    (point : ∀x∈xs,(f x).2≤B) : (any19 f xs).2≤xs.length*(B+2)+1 := by
  induction xs with
  | nil => simp [any19]
  | cons x xs ih =>
    have first := point x (by simp)
    have rest := ih (by intro a ha; exact point a (by simp [ha]))
    simp only [any19,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> omega

def length19 : List α → Costed.Run Nat
  | [] => (0,1)
  | _::xs => let tail := length19 xs; let sum := add19 tail.1 1
      (sum.1,tail.2+sum.2+3)

theorem length_value19 (xs : List α) : (length19 xs).1=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [length19,add_value19,ih,List.length_cons]

theorem length_bound19 (xs : List α) (N : Nat) (bound : xs.length≤N) :
    (length19 xs).2≤xs.length*(bitTariff19 (N+2)+6)+1 := by
  induction xs with
  | nil => simp [length19]
  | cons x xs ih =>
    have rest := ih (by simp only [List.length_cons] at bound; omega)
    have len : xs.length+1≤N := bound
    have a : xs.length.size≤N+2 := (size_linear19 _).trans (by omega)
    have b : (1:Nat).size≤N+2 := by simp
    have c : (evalOp .add xs.length 1).size≤N+2 := (size_linear19 _).trans (by simp [evalOp]; omega)
    have fee := scalar_size_bound19 .add xs.length 1 _ a b c
    simp only [length19,add19,natOp19,length_value19,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

end SmallDiameterColoring.D3C65.SamplingCost19
