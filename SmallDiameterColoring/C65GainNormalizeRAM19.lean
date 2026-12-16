import SmallDiameterColoring.C65GainRawCloseRAM19

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

-- Environments contain explicit table/domain lists, never an Instance-valued oracle.
def normalizeBody19 : Expr :=
  .ite (.isnil (.var 1)) .nil
    (.letE (.call 0 [.pair
      (keyExpr19 (.fst (.fst (.var 1))) (.snd (.fst (.var 1))))
      (keyExpr19 (.fst (.fst (.var 1))) (.snd (.fst (.var 1)))),.var 0])
      (.letE (.call 9004 [.var 1,.snd (.var 2)])
        (.ite (.var 1) (.var 0) (.pair (.fst (.var 3)) (.var 0)))))

def normalizeFee19 (p : Program) (n : Nat) : Nat :=
  memFactor p (3*n+3)+4*(1+(3*(3*n+3)+1)^3)+2*p.length+100

theorem normalize_execution19 {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (hnorm : lookup p 9004=some normalizeBody19)
    (s : Flat19 n) (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (xs : State n) :
    BoundedRun p [pairsVal s.tables,stateVal xs] normalizeBody19
      (stateVal (normalizeDomainsC19 s xs).1)
      (normalizeFee19 p n*(normalizeDomainsC19 s xs).2) := by
  induction xs with
  | nil =>
    refine ⟨6,?_,?_⟩
    · simpa only [normalizeBody19,normalizeDomainsC19,stateVal,pairsVal,List.map_nil,listVal,Nat.size_one] using
        (Eval.ite_pos (no:=Expr.letE (.call 0 [.pair
          (keyExpr19 (.fst (.fst (.var 1))) (.snd (.fst (.var 1))))
          (keyExpr19 (.fst (.fst (.var 1))) (.snd (.fst (.var 1)))),.var 0])
          (.letE (.call 9004 [.var 1,.snd (.var 2)])
          (.ite (.var 1) (.var 0) (.pair (.fst (.var 3)) (.var 0)))))
          (by decide) (Eval.isnil_nil (Eval.var (p:=p) (env:=[pairsVal s.tables,stateVal ([]:State n)]) (i:=1) rfl))
          (Eval.nil _))
    · dsimp only [normalizeDomainsC19,normalizeFee19]
      omega
  | cons x xs ih =>
    let u:=x.1.val
    let c:=x.2.val
    let key:=atomKey19 x.1 x.2
    let env0:=[pairsVal s.tables,stateVal (x::xs)]
    let q:=tableQueryC19 s x.1 x.1 x.2 x.2
    let tail:=normalizeDomainsC19 s xs
    let env1:=boolVal q.1::env0
    let env2:=stateVal tail.1::env1
    have hu:=x.1.isLt
    have hc:=x.2.isLt
    have hk : key≤3*n+3 := by dsimp [key,atomKey19]; omega
    obtain ⟨tm,mem,memCost⟩:=memPair_body_execution p h0 (key,key) s.tables (3*n+3) ⟨hk,hk⟩ bound
    obtain ⟨tr,rec,recCost⟩:=ih
    have size3 : (3:Nat).size=2 := by
      change Nat.size (Nat.bit true 1)=2
      rw [Nat.size_bit (by decide),Nat.size_one]
    have headU : Eval p env0 (.fst (.fst (.var 1))) (.nat u) 4 :=
      Eval.fst (Eval.fst (Eval.var rfl))
    have headC : Eval p env0 (.snd (.fst (.var 1))) (.nat c) 4 :=
      Eval.snd (Eval.fst (Eval.var rfl))
    have keyRun : Eval p env0 (keyExpr19 (.fst (.fst (.var 1))) (.snd (.fst (.var 1)))) (.nat key)
        (11+scalarCost .mul 3 u+scalarCost .add (3*u) c) := by
      have run:=Eval.bin BinOp.add (Eval.bin BinOp.mul (Eval.lit env0 3) headU) headC
      convert run using 1 <;> simp only [keyExpr19,evalOp,key,atomKey19,u,c,size3] <;> omega
    have memArgs : Evals p env0 [.pair
        (keyExpr19 (.fst (.fst (.var 1))) (.snd (.fst (.var 1))))
        (keyExpr19 (.fst (.fst (.var 1))) (.snd (.fst (.var 1)))),.var 0]
        [pairVal (key,key),pairsVal s.tables]
        (27+2*scalarCost .mul 3 u+2*scalarCost .add (3*u) c) := by
      have args:=Evals.cons (Eval.pair keyRun keyRun) (Evals.cons (Eval.var (p:=p) (env:=env0) (i:=0) rfl) (Evals.nil _))
      convert args using 1 <;> first | rfl | omega
    have callMem:=Eval.call memArgs h0 mem
    have recArgs : Evals p env1 [.var 1,.snd (.var 2)]
        [pairsVal s.tables,stateVal xs] 9 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
    have callRec:=Eval.call recArgs hnorm rec
    have post : ∃tp,Eval p env2 (.ite (.var 1) (.var 0) (.pair (.fst (.var 3)) (.var 0)))
        (stateVal (if q.1 then tail.1 else x::tail.1)) tp ∧ tp≤10 := by
      cases hq:q.1 with
      | false =>
        refine ⟨10,?_,le_rfl⟩
        have test : Eval p env2 (.var 1) (.nat 0) 2 := by simpa only [env2,env1,hq,boolVal] using (Eval.var (p:=p) (env:=env2) (i:=1) rfl)
        have pair : Eval p env2 (.pair (.fst (.var 3)) (.var 0)) (stateVal (x::tail.1)) 7 :=
          Eval.pair (Eval.fst (Eval.var rfl)) (Eval.var rfl)
        simpa only [hq,Bool.false_eq_true,↓reduceIte] using (Eval.ite_zero (yes:=.var 0) test pair)
      | true =>
        refine ⟨5,?_,by omega⟩
        have test : Eval p env2 (.var 1) (.nat 1) 2 := by simpa only [env2,env1,hq,boolVal] using (Eval.var (p:=p) (env:=env2) (i:=1) rfl)
        simpa only [hq,↓reduceIte,Nat.size_one] using
          (Eval.ite_pos (no:=.pair (.fst (.var 3)) (.var 0)) (by decide) test (Eval.var (p:=p) (env:=env2) (i:=0) rfl))
    obtain ⟨tp,post,postCost⟩:=post
    have nonnil : Eval p env0 (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    have run:=Eval.ite_zero (yes:=.nil) nonnil (Eval.letE callMem (Eval.letE callRec post))
    refine ⟨3+((27+2*scalarCost .mul 3 u+2*scalarCost .add (3*u) c+tm+p.length+1)+(9+tr+p.length+1+tp+1)+1)+1,?_,?_⟩
    · simpa only [normalizeBody19,normalizeDomainsC19,q,tail,key,tableQueryC19] using run
    · have mulBound:=Arithmetic.scalarCost_bound BinOp.mul 3 u (3*n+3) (by omega) (by dsimp [u];omega) (by simp only [evalOp];dsimp [u];omega)
      have addBound:=Arithmetic.scalarCost_bound BinOp.add (3*u) c (3*n+3) (by dsimp [u];omega) (by dsimp [c];omega) (by simp only [evalOp];dsimp [u,c];omega)
      have memPaid : tm≤normalizeFee19 p n*q.2 := memCost.trans (Nat.mul_le_mul_right _ (by unfold normalizeFee19;omega))
      change _≤normalizeFee19 p n*(q.2+tail.2+10)
      have fee : 4*(1+(3*(3*n+3)+1)^3)+2*p.length+100≤normalizeFee19 p n := by unfold normalizeFee19;omega
      simp only [Nat.mul_add]
      dsimp only [tail] at *
      nlinarith

end SmallDiameterColoring.D3C65.Gain.Physical19
