import SmallDiameterColoring.C65GainUnaryFees20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 Physical19 Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- [x,y,u,a,palette,domains,old vertex words]
def unaryAllBody20 : Expr := .ite (.isnil (.var 6)) (.lit 1)
  (.letE (.call 9622 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.fst (.var 6)])
    (.ite (.var 0) (.call 9634 [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.snd (.var 7)]) (.lit 0)))

def unaryScanExtra20 : Program := [(9634,unaryAllBody20)]
def unaryScanProgram20 : Program := quotientTablesProgram20++unaryScanExtra20

theorem unary_scan_preserves_query20 : PreservesLookup20 quotientQueryProgram20 unaryScanProgram20 := by
  intro label body found
  exact append_preserves_lookup20 quotientTablesProgram20 unaryScanExtra20 label body
    (append_preserves_lookup20 quotientCellProgram20 quotientTablesExtra20 label body
      (append_preserves_lookup20 externalScanProgram20 quotientCellExtra20 label body
        (append_preserves_lookup20 externalProgram20 externalScanExtra20 label body
          (append_preserves_lookup20 quotientQueryProgram20 externalExtra20 label body found))))

def unaryScanUnit20 (n : Nat) : Nat :=
  (unaryScanProgram20.length+1)*1000000000000*(n+10)^6+2*unaryScanProgram20.length+200

theorem unary_all_execution20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19)
    (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1))
    (u : Fin k) (a : Color) (vs : List (Fin (k+1))) :
    BoundedRun unaryScanProgram20 [.nat x.val,.nat y.val,.nat u.val,.nat a.val,
      tripleValue20 (paletteTriple20 p),stateVal s.domains,natsVal (vs.map Fin.val)] unaryAllBody20
      (boolVal (Costed.allM (quotientUnaryC19 s x y p u a) vs).1)
      ((vs.length+1)*unaryScanUnit20 (k+1)) := by
  let code:=unaryScanProgram20
  induction vs with
  | nil =>
    let env:=[Value.nat x.val,.nat y.val,.nat u.val,.nat a.val,
      tripleValue20 (paletteTriple20 p),stateVal s.domains,natsVal []]
    have test : Eval code env (.isnil (.var 6)) (.nat 1) 8 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨8+2+1+1,?_,?_⟩
    · simpa only [unaryAllBody20,Costed.allM,boolVal,ite_true,Nat.size_one] using
        Eval.ite_pos (no:=.letE (.call 9622 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.fst (.var 6)])
          (.ite (.var 0) (.call 9634 [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.snd (.var 7)]) (.lit 0)))
          (by decide : (1:Nat)≠0) test (Eval.lit env 1)
    · simp only [List.length_nil,Nat.zero_add,Nat.one_mul]
      unfold unaryScanUnit20
      omega
  | cons i vs ih =>
    let env0:=[Value.nat x.val,.nat y.val,.nat u.val,.nat a.val,
      tripleValue20 (paletteTriple20 p),stateVal s.domains,natsVal ((i::vs).map Fin.val)]
    let hit:=(quotientUnaryC19 s x y p u a i).1
    let env1:=boolVal hit::env0
    obtain ⟨tc,query,cCost⟩:=quotient_unary_execution20 s x y p u a i
    obtain ⟨tu,lifted,uCost⟩:=eval_transport20 unary_scan_preserves_query20 query
    have paid:=uCost.trans (Nat.mul_le_mul_left (unaryScanProgram20.length+1)
      (cCost.trans (unary_fee_polynomial20 s x y p u a i hl ht)))
    rw [←Nat.mul_assoc] at paid
    have args : Evals code env0 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.fst (.var 6)]
        [.nat x.val,.nat y.val,.nat u.val,.nat a.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,.nat i.val] 37 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _)))))))
    have called:=Eval.call args (show lookup code 9622=some quotientUnaryBody20 from rfl) lifted
    have nonempty : Eval code env0 (.isnil (.var 6)) (.nat 0) 8 := Eval.isnil_pair (Eval.var rfl)
    have stepBound : tu+2*code.length+150≤unaryScanUnit20 (k+1) := by
      unfold unaryScanUnit20
      dsimp only [code] at *
      omega
    cases result:hit with
    | false =>
      have test : Eval code env1 (.var 0) (.nat 0) 1 := by
        simpa only [env1,result,boolVal,ite_false] using Eval.var (p:=code) (env:=env1) (i:=0) rfl
      have final:=Eval.ite_zero (yes:=.call 9634 [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.snd (.var 7)]) test (Eval.lit env1 0)
      refine ⟨8+((37+tu+code.length+1)+(1+1+1)+1)+1,?_,?_⟩
      · have res : (quotientUnaryC19 s x y p u a i).1=false:=result
        simpa only [unaryAllBody20,Costed.allM,res,Bool.false_eq_true,ite_false,boolVal,Nat.size_zero] using
          Eval.ite_zero (yes:=.lit 1) nonempty (Eval.letE called final)
      · have enough : unaryScanUnit20 (k+1)≤(vs.length+1+1)*unaryScanUnit20 (k+1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        change _≤(vs.length+1+1)*unaryScanUnit20 (k+1)
        omega
    | true =>
      obtain ⟨tr,recursive,rCost⟩:=ih
      have recArgs : Evals code env1 [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.snd (.var 7)]
          [.nat x.val,.nat y.val,.nat u.val,.nat a.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,natsVal (vs.map Fin.val)] 44 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)))))))
      have recCall:=Eval.call recArgs (show lookup code 9634=some unaryAllBody20 from rfl) recursive
      have test : Eval code env1 (.var 0) (.nat 1) 1 := by
        simpa only [env1,result,boolVal,ite_true] using Eval.var (p:=code) (env:=env1) (i:=0) rfl
      have final:=Eval.ite_pos (no:=.lit 0) (by decide : (1:Nat)≠0) test recCall
      refine ⟨8+((37+tu+code.length+1)+(1+(44+tr+code.length+1)+1+1)+1)+1,?_,?_⟩
      · have res : (quotientUnaryC19 s x y p u a i).1=true:=result
        simpa only [unaryAllBody20,Costed.allM,res,ite_true,Nat.size_one] using
          Eval.ite_zero (yes:=.lit 1) nonempty (Eval.letE called final)
      · change _≤(vs.length+1+1)*unaryScanUnit20 (k+1)
        rw [Nat.add_mul,Nat.one_mul]
        omega

end SmallDiameterColoring.D3C65.Gain.Physical20
