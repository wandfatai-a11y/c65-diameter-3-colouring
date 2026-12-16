import SmallDiameterColoring.C65GainExternalCell20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19 Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem owner_limits20 {n : Nat} (x y i : Fin n) :
    ownerNat19 x.val y.val i.val≤n ∧
      ownerTariff19 x.val y.val i.val≤3*(1+(3*(n+4)+1)^3)+30 := by
  let t:=if i.val=y.val then x.val else i.val
  have hx:=x.isLt;have hy:=y.isLt;have hi:=i.isLt
  have ht : t≤n := by dsimp only [t];split <;> omega
  have eq:=Arithmetic.scalarCost_bound .eq i.val y.val (n+4) (by omega) (by omega)
    (by simp only [evalOp];split <;> omega)
  have lt:=Arithmetic.scalarCost_bound .lt t y.val (n+4) (by omega) (by omega)
    (by simp only [evalOp];split <;> omega)
  have sub:=Arithmetic.scalarCost_bound .sub t 1 (n+4) (by omega) (by omega)
    (by simp only [evalOp];omega)
  constructor
  · change (if t<y.val then t else t-1)≤n
    split <;> omega
  · change 30+scalarCost .eq i.val y.val+scalarCost .lt t y.val+scalarCost .sub t 1≤_
    omega

def externalUniformFee20 {n : Nat} (s : Flat19 n) : Nat :=
  10*(1+(3*(n+4)+1)^3)+(externalProgram20.length+1)*mappedCellFee20 s+3*externalProgram20.length+500

theorem external_cell_uniform20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1))
    (u v : Fin k) (i j : Fin (k+1)) :
    externalCellFee20 s x y u v i j≤externalUniformFee20 s := by
  obtain ⟨oi,ci⟩:=owner_limits20 x y i
  obtain ⟨oj,cj⟩:=owner_limits20 x y j
  have hu:=u.isLt;have hv:=v.isLt
  have ei:=Arithmetic.scalarCost_bound .eq (ownerNat19 x.val y.val i.val) u.val (k+1+4)
    (by omega) (by omega) (by simp only [evalOp];split <;> omega)
  have ej:=Arithmetic.scalarCost_bound .eq (ownerNat19 x.val y.val j.val) v.val (k+1+4)
    (by omega) (by omega) (by simp only [evalOp];split <;> omega)
  unfold externalCellFee20 externalUniformFee20
  omega

-- [x,y,u,a,v,b,palette,tables,list of old quads]. Each visit inspects the
-- physical owners/palettes/table, and recursion short-circuits exactly at false.
def externalAllBody20 : Expr := .ite (.isnil (.var 8)) (.lit 1)
  (.letE (.call 9624 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,
    .fst (.fst (.fst (.var 8))),.fst (.snd (.fst (.var 8)))])
    (.ite (.var 0)
      (.call 9627 [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.snd (.var 9)]) (.lit 0)))

def externalScanExtra20 : Program := [(9627,externalAllBody20)]
def externalScanProgram20 : Program := externalProgram20++externalScanExtra20
def externalScanUnit20 {n : Nat} (s : Flat19 n) : Nat :=
  (externalScanProgram20.length+1)*externalUniformFee20 s+2*externalScanProgram20.length+300

theorem external_all_execution20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19)
    (bound : ∀z∈s.tables,z.1≤3*(k+1)+3 ∧ z.2≤3*(k+1)+3)
    (m : ClosureMove k) (ms : List (ClosureMove (k+1))) :
    BoundedRun externalScanProgram20 [.nat x.val,.nat y.val,.nat m.1.val,.nat m.2.1.val,
      .nat m.2.2.1.val,.nat m.2.2.2.val,tripleValue20 (paletteTriple20 p),pairsVal s.tables,quadListVal19 ms]
      externalAllBody20 (boolVal (Costed.allM (fun z => quotientExternalC19 s x y p m (z.1,z.2.2.1)) ms).1)
      ((ms.length+1)*externalScanUnit20 s) := by
  let code:=externalScanProgram20
  induction ms with
  | nil =>
    have test : Eval code [.nat x.val,.nat y.val,.nat m.1.val,.nat m.2.1.val,
        .nat m.2.2.1.val,.nat m.2.2.2.val,tripleValue20 (paletteTriple20 p),pairsVal s.tables,quadListVal19 ([] : List (ClosureMove (k+1)))]
        (.isnil (.var 8)) (.nat 1) 10 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨10+2+1+1,?_,?_⟩
    · simpa only [externalAllBody20,Costed.allM,boolVal,ite_true,Nat.size_one] using
        Eval.ite_pos (no:=.letE (.call 9624 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,
          .fst (.fst (.fst (.var 8))),.fst (.snd (.fst (.var 8)))])
          (.ite (.var 0) (.call 9627 [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.snd (.var 9)]) (.lit 0)))
          (by decide : (1:Nat)≠0) test (Eval.lit _ 1)
    · simp only [List.length_nil,Nat.zero_add,Nat.one_mul]
      unfold externalScanUnit20
      omega
  | cons z ms ih =>
    let env0:=[Value.nat x.val,.nat y.val,.nat m.1.val,.nat m.2.1.val,.nat m.2.2.1.val,.nat m.2.2.2.val,
      tripleValue20 (paletteTriple20 p),pairsVal s.tables,quadListVal19 (z::ms)]
    let hit:=(quotientExternalC19 s x y p m (z.1,z.2.2.1)).1
    let env1:=boolVal hit::env0
    obtain ⟨tc,cell,cCost⟩:=external_cell_execution20 s x y p bound m z.1 z.2.2.1
    obtain ⟨tu,lifted,uCost⟩:=eval_append20 externalScanExtra20 cell
    have uniform:=cCost.trans (external_cell_uniform20 s x y m.1 m.2.2.1 z.1 z.2.2.1)
    have paid:=uCost.trans (Nat.mul_le_mul_left (externalScanProgram20.length+1) uniform)
    have args : Evals code env0 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,
        .fst (.fst (.fst (.var 8))),.fst (.snd (.fst (.var 8)))]
        [.nat x.val,.nat y.val,.nat m.1.val,.nat m.2.1.val,.nat m.2.2.1.val,.nat m.2.2.2.val,
          tripleValue20 (paletteTriple20 p),pairsVal s.tables,.nat z.1.val,.nat z.2.2.1.val] 71 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.fst (Eval.fst (Eval.fst (Eval.var rfl))))
            (Evals.cons (Eval.fst (Eval.snd (Eval.fst (Eval.var rfl)))) (Evals.nil _))))))))))
    have called:=Eval.call args (show lookup code 9624=some externalCellBody20 from rfl) lifted
    have nonempty : Eval code env0 (.isnil (.var 8)) (.nat 0) 10 := Eval.isnil_pair (Eval.var rfl)
    have stepBound : tu+2*code.length+200≤externalScanUnit20 s := by
      unfold externalScanUnit20
      dsimp only [code] at *
      omega
    cases result:hit with
    | false =>
      have test : Eval code env1 (.var 0) (.nat 0) 1 := by
        simpa only [env1,result,boolVal,ite_false] using Eval.var (p:=code) (env:=env1) (i:=0) rfl
      have final:=Eval.ite_zero (yes:=.call 9627 [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.snd (.var 9)]) test (Eval.lit env1 0)
      refine ⟨10+((71+tu+code.length+1)+(1+1+1)+1)+1,?_,?_⟩
      · have res : (quotientExternalC19 s x y p m (z.1,z.2.2.1)).1=false:=result
        simpa only [externalAllBody20,Costed.allM,res,Bool.false_eq_true,ite_false,boolVal,Nat.size_zero] using
          Eval.ite_zero (yes:=.lit 1) nonempty (Eval.letE called final)
      · have enough : externalScanUnit20 s≤(ms.length+1+1)*externalScanUnit20 s :=
          Nat.le_mul_of_pos_left _ (by omega)
        change _≤(ms.length+1+1)*externalScanUnit20 s
        omega
    | true =>
      obtain ⟨tr,recursive,rCost⟩:=ih
      have recArgs : Evals code env1 [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.snd (.var 9)]
          [.nat x.val,.nat y.val,.nat m.1.val,.nat m.2.1.val,.nat m.2.2.1.val,.nat m.2.2.2.val,
            tripleValue20 (paletteTriple20 p),pairsVal s.tables,quadListVal19 ms] 65 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
            (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)))))))))
      have recCall:=Eval.call recArgs (show lookup code 9627=some externalAllBody20 from rfl) recursive
      have test : Eval code env1 (.var 0) (.nat 1) 1 := by
        simpa only [env1,result,boolVal,ite_true] using Eval.var (p:=code) (env:=env1) (i:=0) rfl
      have final:=Eval.ite_pos (no:=.lit 0) (by decide : (1:Nat)≠0) test recCall
      refine ⟨10+((71+tu+code.length+1)+(1+(65+tr+code.length+1)+1+1)+1)+1,?_,?_⟩
      · have res : (quotientExternalC19 s x y p m (z.1,z.2.2.1)).1=true:=result
        simpa only [externalAllBody20,Costed.allM,res,ite_true,Nat.size_one] using
          Eval.ite_zero (yes:=.lit 1) nonempty (Eval.letE called final)
      · change _≤(ms.length+1+1)*externalScanUnit20 s
        rw [Nat.add_mul,Nat.one_mul]
        omega

end SmallDiameterColoring.D3C65.Gain.Physical20
