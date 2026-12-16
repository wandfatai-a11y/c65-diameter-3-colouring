import SmallDiameterColoring.C65SamplingPaths19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 Sampling
set_option maxHeartbeats 2000000

def ternaries19 {n : Nat} (s : State n) : Costed.Run (List (Fin n)) :=
  let vertices := rangeFin19 n
  let kept := Costed.filterM (ternary19 s) vertices.1
  (kept.1,vertices.2+kept.2+1)

theorem ternaries_value19 {n : Nat} (s : State n) : (ternaries19 s).1=ternaryVertices s := by
  simp only [ternaries19,Costed.filterM_value,rangeFin19,ternary_value19,ternaryVertices]

def ternariesBudget19 (n L : Nat) : Nat := rangeBudget19 n+n*(ternaryBudget19 n L+4)+2

theorem ternaries_bound19 {n : Nat} (s : State n) : (ternaries19 s).2≤ternariesBudget19 n s.length := by
  have scan:=Costed.filterM_bound (ternary19 s) (rangeFin19 n).1 (ternaryBudget19 n s.length)
    (by intro v hv; exact ternary_bound19 s v)
  have range:=range_bound19 n
  unfold rangeFin19 at range scan
  simp only [List.length_finRange] at scan
  unfold ternaries19 rangeFin19 ternariesBudget19
  dsimp only
  omega

theorem ternaries_length19 {n : Nat} (s : State n) : (ternaries19 s).1.length≤n := by
  rw [ternaries_value19]
  exact (List.length_filter_le _ _).trans (by simp)

def index19 {n : Nat} (v : Fin n) : List (Fin n) → Costed.Run Nat
  | [] => (0,1)
  | x::xs =>
    let eq := eq19 v.val x.val
    if eq.1 then (0,eq.2+2) else
      let rest := index19 v xs
      let next := add19 rest.1 1
      (next.1,eq.2+rest.2+next.2+3)

theorem index_value19 {n : Nat} (v : Fin n) (xs : List (Fin n)) : (index19 v xs).1=xs.idxOf v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [index19,eq19,add_value19,ih,List.idxOf_cons]
    by_cases h : v=x
    · subst v; simp
    · have hv : v.val≠x.val := fun eq => h (Fin.ext eq)
      have hx : x≠v := Ne.symm h
      simp [h,hx,hv,cond_eq_if,beq_iff_eq]

theorem index_length19 {n : Nat} (v : Fin n) (xs : List (Fin n)) : (index19 v xs).1≤xs.length := by
  induction xs with
  | nil => simp [index19]
  | cons x xs ih =>
    simp only [index19,List.length_cons]
    split
    · omega
    · simp only [add_value19]
      omega

def indexBudget19 (n k : Nat) : Nat := k*(2*bitTariff19 (indexBits19 n n)+12)+1

theorem index_bound19 {n : Nat} (v : Fin n) (xs : List (Fin n)) (length : xs.length≤n) :
    (index19 v xs).2≤ indexBudget19 n xs.length := by
  induction xs with
  | nil => simp [index19,indexBudget19]
  | cons x xs ih =>
    have rest:=ih (by simp only [List.length_cons] at length; omega)
    have sv : v.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=v.isLt; unfold indexBits19; omega)
    have sx : x.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=x.isLt; unfold indexBits19; omega)
    have eq:=eq_bound19 sv sx (by unfold indexBits19; omega)
    have iv:=index_length19 v xs
    have sa : (index19 v xs).1.size≤ indexBits19 n n := (size_linear19 _).trans (by unfold indexBits19; simp only [List.length_cons] at length; omega)
    have sb : (1:Nat).size≤ indexBits19 n n := by simp [indexBits19]
    have sc : (evalOp .add (index19 v xs).1 1).size≤ indexBits19 n n :=
      (size_linear19 _).trans (by unfold indexBits19; simp only [List.length_cons] at length; simp only [evalOp]; omega)
    have add:=scalar_size_bound19 .add (index19 v xs).1 1 _ sa sb sc
    unfold indexBudget19 at rest ⊢
    simp only [index19,List.length_cons,Nat.add_mul,Nat.one_mul]
    split
    · omega
    · simp only [add19,natOp19]
      omega

def selectedLabel19 {n p : Nat} (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) (v : Fin n) : Costed.Run Bool :=
  let vertices := ternaries19 s
  let index := index19 v vertices.1
  let label := natOp19 .mod index.1 p
  let product := mul19 seed.1.val label.1
  let shift := add19 product.1 seed.2.val
  let residue := natOp19 .mod shift.1 p
  let test := lt19 residue.1 j
  (test.1,vertices.2+index.2+label.2+product.2+shift.2+residue.2+test.2+6)

theorem selected_label_value19 {n p : Nat} (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) (v : Fin n) :
    (selectedLabel19 s hp j seed v).1=selectedLabel17 s hp j seed v := by
  simp only [selectedLabel19,ternaries_value19,index_value19,natOp19,evalOp,mul_value19,add_value19,lt_value19,
    selectedLabel17,affine,rawLabel]

def labelMagnitude19 (n p j : Nat) : Nat := (n+p+j+3)^2
def labelBudget19 (n L p j : Nat) : Nat := ternariesBudget19 n L+indexBudget19 n n+
  5*bitTariff19 (labelMagnitude19 n p j+1)+23

theorem operation_value_fee19 (op : BinOp) (a b V : Nat) (ha : a≤V) (hb : b≤V) (hc : evalOp op a b≤V) :
    (natOp19 op a b).2≤3+bitTariff19 (V+1) := by
  have a':= (size_linear19 a).trans (Nat.add_le_add_right ha 1)
  have b':= (size_linear19 b).trans (Nat.add_le_add_right hb 1)
  have c':= (size_linear19 (evalOp op a b)).trans (Nat.add_le_add_right hc 1)
  exact Nat.add_le_add_left (scalar_size_bound19 op a b _ a' b' c') 3

theorem selected_label_bound19 {n p : Nat} (s : State n) (hp : 0<p) (j : Nat) (seed : Seed p) (v : Fin n) :
    (selectedLabel19 s hp j seed v).2≤labelBudget19 n s.length p j := by
  let k := (index19 v (ternaries19 s).1).1
  let x := k%p
  let a := seed.1.val*x
  let b := a+seed.2.val
  have kl : k≤n := (index_length19 v _).trans (ternaries_length19 s)
  have xl : x≤n := (Nat.mod_le _ _).trans kl
  have sl : seed.1.val≤p := seed.1.isLt.le
  have tl : seed.2.val≤p := seed.2.isLt.le
  have al : a≤p*n := Nat.mul_le_mul sl xl
  have bl : b≤p*n+p := Nat.add_le_add al tl
  let V := labelMagnitude19 n p j
  have power : n+p+j+3≤V := Nat.le_self_pow (by decide : (2:Nat)≠0) _
  have nv : n≤V := (by omega : n≤n+p+j+3).trans power
  have pv : p≤V := (by omega : p≤n+p+j+3).trans power
  have jv : j≤V := (by omega : j≤n+p+j+3).trans power
  have av : a≤V := by dsimp [V,labelMagnitude19]; nlinarith
  have bv : b≤V := by dsimp [V,labelMagnitude19]; nlinarith
  have modl := operation_value_fee19 .mod k p V (kl.trans nv) pv ((Nat.mod_le _ _).trans (kl.trans nv))
  have mul := operation_value_fee19 .mul seed.1.val x V (sl.trans pv) (xl.trans nv) av
  have add := operation_value_fee19 .add a seed.2.val V av (tl.trans pv) bv
  have modr := operation_value_fee19 .mod b p V bv pv ((Nat.mod_le _ _).trans bv)
  have cmp : (natOp19 .lt (b%p) j).2≤3+bitTariff19 (V+1) := by
    apply operation_value_fee19 .lt _ _ V ((Nat.mod_le _ _).trans bv) jv
    simp only [evalOp]
    split <;> dsimp [V,labelMagnitude19] <;> nlinarith
  have verts := ternaries_bound19 s
  have idx := index_bound19 v (ternaries19 s).1 (ternaries_length19 s)
  have idx' := idx.trans (by unfold indexBudget19; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (ternaries_length19 s)) 1)
  change (selectedLabel19 s hp j seed v).2≤ternariesBudget19 n s.length+indexBudget19 n n+5*bitTariff19 (V+1)+23
  dsimp only [selectedLabel19,mul19,add19,lt19]
  dsimp only [k,x,a,b] at modl mul add modr cmp
  dsimp only [natOp19,evalOp] at modl mul add modr cmp ⊢
  unfold indexBudget19 at idx' ⊢
  omega

end SmallDiameterColoring.D3C65.SamplingCost19
