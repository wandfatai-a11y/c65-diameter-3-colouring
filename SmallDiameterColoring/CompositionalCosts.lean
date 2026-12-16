import SmallDiameterColoring.IncidenceQueryCost

namespace SmallDiameterColoring
namespace Costed

abbrev Run (α : Type) := α × Nat

def ret (a : α) : Run α := (a,1)

def bind (x : Run α) (f : α → Run β) : Run β :=
  let y := f x.1
  (y.1,x.2+y.2+1)

theorem bind_value (x : Run α) (f : α → Run β) : (bind x f).1 = (f x.1).1 := rfl

theorem bind_bound (x : Run α) (f : α → Run β) (A B : Nat)
    (hx : x.2 ≤ A) (hf : (f x.1).2 ≤ B) : (bind x f).2 ≤ A+B+1 := by
  simp only [bind]
  omega

def mapM (f : α → Run β) : List α → Run (List β)
  | [] => ([],1)
  | x::xs => let a := f x; let b := mapM f xs; (a.1::b.1,a.2+b.2+3)

theorem mapM_value (f : α → Run β) (xs : List α) :
    (mapM f xs).1 = xs.map (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mapM,List.map_cons,ih]

theorem mapM_bound (f : α → Run β) (xs : List α) (B : Nat)
    (hf : ∀ x ∈ xs, (f x).2 ≤ B) : (mapM f xs).2 ≤ xs.length*(B+3)+1 := by
  induction xs with
  | nil => simp [mapM]
  | cons x xs ih =>
    have hx := hf x (by simp)
    have ht := ih (by intro y hy; exact hf y (by simp [hy]))
    simp only [mapM,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def filterMapM (f : α → Run (Option β)) : List α → Run (List β)
  | [] => ([],1)
  | x::xs =>
    let a := f x
    let b := filterMapM f xs
    (match a.1 with | none => b.1 | some y => y::b.1,a.2+b.2+3)

theorem filterMapM_value (f : α → Run (Option β)) (xs : List α) :
    (filterMapM f xs).1 = xs.filterMap (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterMapM,List.filterMap_cons,ih]
    cases (f x).1 <;> rfl

theorem filterMapM_bound (f : α → Run (Option β)) (xs : List α) (B : Nat)
    (hf : ∀ x ∈ xs, (f x).2 ≤ B) : (filterMapM f xs).2 ≤ xs.length*(B+3)+1 := by
  induction xs with
  | nil => simp [filterMapM]
  | cons x xs ih =>
    have hx := hf x (by simp)
    have ht := ih (by intro y hy; exact hf y (by simp [hy]))
    simp only [filterMapM,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def filterM (f : α → Run Bool) (xs : List α) : Run (List α) :=
  filterMapM (fun x => let test := f x; (if test.1 then some x else none,test.2+1)) xs

theorem filterM_value (f : α → Run Bool) (xs : List α) :
    (filterM f xs).1 = xs.filter (fun x => (f x).1) := by
  simp only [filterM,filterMapM_value]
  simpa only [Option.guard] using congrFun (List.filterMap_eq_filter (p := fun x => (f x).1)) xs

theorem filterM_bound (f : α → Run Bool) (xs : List α) (B : Nat)
    (hf : ∀ x ∈ xs, (f x).2 ≤ B) : (filterM f xs).2 ≤ xs.length*(B+4)+1 := by
  exact filterMapM_bound _ xs (B+1) (by intro x hx; have hh := hf x hx; dsimp; omega)

def allM (f : α → Run Bool) : List α → Run Bool
  | [] => (true,1)
  | x::xs =>
    let a := f x
    if a.1 then let b := allM f xs; (b.1,a.2+b.2+2)
    else (false,a.2+2)

theorem allM_value (f : α → Run Bool) (xs : List α) :
    (allM f xs).1 = xs.all (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases he : (f x).1 <;> simp [allM,he,ih]

theorem allM_bound (f : α → Run Bool) (xs : List α) (B : Nat)
    (hf : ∀ x ∈ xs, (f x).2 ≤ B) : (allM f xs).2 ≤ xs.length*(B+2)+1 := by
  induction xs with
  | nil => simp [allM]
  | cons x xs ih =>
    have hx := hf x (by simp)
    have ht := ih (by intro y hy; exact hf y (by simp [hy]))
    simp only [allM]
    split <;> simp only [List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

def findSomeM (f : α → Run (Option β)) : List α → Run (Option β)
  | [] => (none,1)
  | x::xs =>
    let a := f x
    match a.1 with
    | some y => (some y,a.2+2)
    | none => let b := findSomeM f xs; (b.1,a.2+b.2+2)

theorem findSomeM_value (f : α → Run (Option β)) (xs : List α) :
    (findSomeM f xs).1 = xs.findSome? (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases he : (f x).1 <;> simp [findSomeM,List.findSome?_cons,he,ih]

theorem findSomeM_bound (f : α → Run (Option β)) (xs : List α) (B : Nat)
    (hf : ∀ x ∈ xs, (f x).2 ≤ B) : (findSomeM f xs).2 ≤ xs.length*(B+2)+1 := by
  induction xs with
  | nil => simp [findSomeM]
  | cons x xs ih =>
    have hx := hf x (by simp)
    have ht := ih (by intro y hy; exact hf y (by simp [hy]))
    simp only [findSomeM]
    split <;> simp only [List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

def flatMapM (f : α → Run (List β)) : List α → Run (List β)
  | [] => ([],1)
  | x::xs =>
    let a := f x
    let b := flatMapM f xs
    let z := Exec.appendC a.1 b.1
    (z.1,a.2+b.2+z.2+2)

theorem flatMapM_value (f : α → Run (List β)) (xs : List α) :
    (flatMapM f xs).1 = xs.flatMap (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [flatMapM,(Exec.appendC_spec _ _).1,List.flatMap_cons,ih]

theorem flatMapM_bound (f : α → Run (List β)) (xs : List α) (B L : Nat)
    (hf : ∀ x ∈ xs, (f x).2 ≤ B ∧ (f x).1.length ≤ L) :
    (flatMapM f xs).2 ≤ xs.length*(B+L+3)+1 := by
  induction xs with
  | nil => simp [flatMapM]
  | cons x xs ih =>
    have hx := hf x (by simp)
    have ht := ih (by intro y hy; exact hf y (by simp [hy]))
    simp only [flatMapM,(Exec.appendC_spec _ _).2,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

end Costed
end SmallDiameterColoring

