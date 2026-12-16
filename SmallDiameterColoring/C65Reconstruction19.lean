import SmallDiameterColoring.C65FiniteQuotient18
import SmallDiameterColoring.ArithmeticPrograms14
import SmallDiameterColoring.C65GainFiniteMerge18

namespace SmallDiameterColoring.D3C65.Reconstruction19
open SIM14 FiniteQuotient18

def ownerNat19 (v y u : Nat) : Nat :=
  let x:=if u=y then v else u
  if x<y then x else x-1

theorem succAbove_index19 {k : Nat} (y : Fin (k+1)) (j : Fin k) :
    j.val=if (y.succAbove j).val<y.val then (y.succAbove j).val else (y.succAbove j).val-1 := by
  by_cases h : j.castSucc<y
  · have hv : j.val<y.val := h
    rw [Fin.succAbove_of_castSucc_lt y j h]
    change j.val=if j.val<y.val then j.val else j.val-1
    rw [if_pos hv]
  · have hv : y.val≤j.val := by exact Nat.le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc y j (le_of_not_gt h)]
    simp only [Fin.val_succ]
    rw [if_neg (by omega)]
    omega

theorem owner_nat_source19 {k : Nat} (v y : Fin (k+1)) (hne : v≠y) (u : Fin (k+1)) :
    ownerNat19 v.val y.val u.val=(owner18 v y hne u).val := by
  have sec := congrArg Subtype.val ((keptEquiv18 y).apply_symm_apply (D3.collapse v y hne u))
  change y.succAbove (owner18 v y hne u)=(D3.collapse v y hne u).val at sec
  have index := succAbove_index19 y (owner18 v y hne u)
  rw [sec] at index
  have value : (D3.collapse v y hne u).val.val=(if u.val=y.val then v.val else u.val) := by
    by_cases eq : u=y
    · subst u; simp [D3.collapse]
    · have neq : u.val≠y.val := by intro h; exact eq (Fin.ext h)
      simp [D3.collapse,eq,neq]
  rw [value] at index
  exact index.symm

/-- A closed first-order RAM expression. Only equality, comparison and
    subtraction occur; neither owner18 nor a host function is an instruction. -/
def ownerBody19 : Expr :=
  .letE (.ite (.bin .eq (.var 2) (.var 1)) (.var 0) (.var 2))
    (.ite (.bin .lt (.var 0) (.var 2)) (.var 0) (.bin .sub (.var 0) (.lit 1)))

def ownerTariff19 (v y u : Nat) : Nat :=
  30+scalarCost .eq u y+scalarCost .lt (if u=y then v else u) y+
    scalarCost .sub (if u=y then v else u) 1

theorem owner_execution19 (p : Program) (v y u : Nat) :
    ∃t,Eval p [.nat v,.nat y,.nat u] ownerBody19 (.nat (ownerNat19 v y u)) t ∧
      t≤ownerTariff19 v y u := by
  let x:=if u=y then v else u
  have select : ∃t,Eval p [.nat v,.nat y,.nat u]
      (.ite (.bin .eq (.var 2) (.var 1)) (.var 0) (.var 2)) (.nat x) t ∧
        t≤scalarCost .eq u y+10 := by
    have cond : Eval p [.nat v,.nat y,.nat u] (.bin .eq (.var 2) (.var 1))
        (.nat (evalOp .eq u y)) (3+2+scalarCost .eq u y) :=
      Eval.bin .eq (Eval.var (by rfl)) (Eval.var (by rfl))
    by_cases eq : u=y
    · have c : Eval p [.nat v,.nat y,.nat u] (.bin .eq (.var 2) (.var 1)) (.nat 1)
          (3+2+scalarCost .eq u y) := by simpa [evalOp,eq] using cond
      refine ⟨(3+2+scalarCost .eq u y)+1+Nat.size 1+1,?_,?_⟩
      · simpa only [x,if_pos eq] using (Eval.ite_pos (no:=.var 2) (by decide : (1:Nat)≠0) c (Eval.var (i:=0) (by rfl)))
      · simp [Nat.size_one];omega
    · have c : Eval p [.nat v,.nat y,.nat u] (.bin .eq (.var 2) (.var 1)) (.nat 0)
          (3+2+scalarCost .eq u y) := by simpa [evalOp,eq] using cond
      refine ⟨(3+2+scalarCost .eq u y)+3+1,?_,?_⟩
      · simpa only [x,if_neg eq] using (Eval.ite_zero (yes:=.var 0) c (Eval.var (i:=2) (by rfl)))
      · omega
  obtain ⟨ts,hs,bs⟩:=select
  have cond : Eval p [.nat x,.nat v,.nat y,.nat u] (.bin .lt (.var 0) (.var 2))
      (.nat (evalOp .lt x y)) (1+3+scalarCost .lt x y) :=
    Eval.bin .lt (Eval.var (by rfl)) (Eval.var (by rfl))
  by_cases lt : x<y
  · have c : Eval p [.nat x,.nat v,.nat y,.nat u] (.bin .lt (.var 0) (.var 2))
        (.nat 1) (1+3+scalarCost .lt x y) := by simpa [evalOp,lt] using cond
    have body:=Eval.ite_pos (no:=.bin .sub (.var 0) (.lit 1)) (by decide : (1:Nat)≠0) c (Eval.var (i:=0) (by rfl))
    refine ⟨ts+(1+3+scalarCost .lt x y+1+Nat.size 1+1)+1,?_,?_⟩
    · have result : ownerNat19 v y u=x := by change (if x<y then x else x-1)=x; rw [if_pos lt]
      rw [result]
      exact Eval.letE hs body
    · simp only [ownerTariff19,Nat.size_one] at *; dsimp [x] at *;omega
  · have c : Eval p [.nat x,.nat v,.nat y,.nat u] (.bin .lt (.var 0) (.var 2))
        (.nat 0) (1+3+scalarCost .lt x y) := by simpa [evalOp,lt] using cond
    have sub : Eval p [.nat x,.nat v,.nat y,.nat u] (.bin .sub (.var 0) (.lit 1))
        (.nat (x-1)) (1+2+scalarCost .sub x 1) := by
      simpa only [evalOp,Nat.size_one] using Eval.bin .sub (Eval.var (by rfl)) (Eval.lit _ 1)
    have body:=Eval.ite_zero (yes:=.var 0) c sub
    refine ⟨ts+(1+3+scalarCost .lt x y+(1+2+scalarCost .sub x 1)+1)+1,?_,?_⟩
    · have result : ownerNat19 v y u=x-1 := by change (if x<y then x else x-1)=x-1; rw [if_neg lt]
      rw [result]
      exact Eval.letE hs body
    · simp only [ownerTariff19] at *; dsimp [x] at *;omega

end SmallDiameterColoring.D3C65.Reconstruction19
