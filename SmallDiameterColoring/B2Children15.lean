import SmallDiameterColoring.B2Selection15

namespace SmallDiameterColoring.SIM14.Propagation

def excludedBody15 : Expr := .call 3 [.var 0,.var 1]
def shortChildBody15 : Expr := .letE (.call 38 [.var 2,.var 1]) (.call 5 [.var 1,.var 0,.var 4])
def keepTwoTail15 : Expr := .ite (.var 0) .nil (.pair (.var 2) .nil)
def keepTwoHead15 : Expr := .ite (.var 2) (.var 0) (.pair (.var 4) (.var 0))
def keepTwo15 : Expr := .letE keepTwoTail15 keepTwoHead15
def b2ChildrenBody15 : Expr :=
  .letE (.call 35 [.var 0,.var 1,.var 2,.var 3])
    (.letE (.call 39 [.var 1,.var 2,.pair (.var 3) (.var 0),.var 4])
      (.letE (.call 17 [.var 2,.var 3,.pair (.var 4) (.var 1),.var 5])
        (.letE (.call 12 [.var 1,.var 6])
          (.letE (.call 12 [.var 1,.var 7]) keepTwo15))))

def statesVal15 {n : Nat} (xs : List (Exec.State n)) : Value := listVal (xs.map stateVal)
def twoValue15 (rs rl : Bool) (short long : Value) : Value :=
  let tail := if rl then Value.nil else .pair long .nil
  if rs then tail else .pair short tail

theorem excluded_eq_erase15 {n : Nat} (s : Exec.State n) (v : Fin n) (c : Color) :
    Exec.excluded s v c=Exec.erase s v c := by
  unfold Exec.excluded Exec.erase
  congr 1
  funext item
  rcases item with ⟨x,y⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,ne_eq,Prod.mk.injEq]
  tauto

theorem excluded_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h3 : lookup p 3=some eraseBody) (s : Exec.State n) (v : Fin n) (c : Color) :
    BoundedRun p [pairVal (indexPair (v,c)),stateVal s] excludedBody15 (stateVal (Exec.excluded s v c))
      (eraseFactor p (n+3)*(s.length+1)+p.length+20) := by
  obtain ⟨t,ht,hT⟩ := erase_source_execution p h0 h3 s v c
  rw [(Exec.eraseC_spec s v c).1,←excluded_eq_erase15] at ht
  rw [(Exec.eraseC_spec s v c).2] at hT
  refine ⟨_,Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))) h3 ht,?_⟩
  omega

def shortChildTime15 (p : Program) (n : Nat) :=
  eraseFactor p (n+3)*(3*n+1)+saturateFactor p n*Exec.polynomial n+3*p.length+100
def longChildTime15 (p : Program) (n : Nat) := childFactor p n*(18*n+Exec.polynomial n+2)
def rejectionTime15 (p : Program) (n : Nat) := rejectFactor p n*(n*(9*n+14)+n+3)
def b2ChildrenTime15 (p : Program) (n : Nat) :=
  bestColorTime15 p n+shortChildTime15 p n+longChildTime15 p n+2*rejectionTime15 p n+10*p.length+500

structure B2ChildCode15 (p : Program) : Prop where
  h0 : lookup p 0=some memPairBody
  h1 : lookup p 1=some eligibleBody
  h2 : lookup p 2=some findBody
  h3 : lookup p 3=some eraseBody
  h4 : lookup p 4=some movesBody
  h5 : lookup p 5=some saturateBody
  h7 : lookup p 7=some moveTargetsBody
  h8 : lookup p 8=some moveColorsBody
  h9 : lookup p 9=some moveOriginsBody
  h10 : lookup p 10=some emptyAtBody
  h11 : lookup p 11=some emptyScanBody
  h12 : lookup p 12=some rejectBody
  h14 : lookup p 14=some muScanBody
  h16 : lookup p 16=some assignedBody
  h17 : lookup p 17=some childBody
  h20 : lookup p 20=some ternaryBody15
  h25 : lookup p 25=some binaryBody15
  h26 : lookup p 26=some pathBody15
  h27 : lookup p 27=some pathFindBody15
  h28 : lookup p 28=some pathSearchBody15
  h29 : lookup p 29=some destBody15
  h30 : lookup p 30=some witnessBody15
  h33 : lookup p 33=some hitsScanBody15
  h34 : lookup p 34=some hitsBody15
  h35 : lookup p 35=some bestColorBody15
  h38 : lookup p 38=some excludedBody15
  h39 : lookup p 39=some shortChildBody15
  h100 : lookup p 100=some Arithmetic.appendBody
  h101 : lookup p 101=some Arithmetic.rangeBody

theorem shortChild_source_execution15 {n : Nat} (p : Program) (code : B2ChildCode15 p)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (v : Fin n) (c : Color) :
    BoundedRun p [edgesVal g,stateVal s,pairVal (indexPair (v,c)),.nat n] shortChildBody15
      (stateVal (Exec.shortChildC g s v c).1) (shortChildTime15 p n) := by
  let env0 := [edgesVal g,stateVal s,pairVal (indexPair (v,c)),.nat n]
  let current := Exec.excluded s v c
  let env1 := stateVal current::env0
  obtain ⟨te,heval,hE⟩ := excluded_source_execution15 p code.h0 code.h3 s v c
  have heCall : Eval p env0 (.call 38 [.var 2,.var 1]) (stateVal current) (8+te+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env0))) code.h38 heval
  obtain ⟨ts,hseval,hS⟩ := saturate_source_execution p code.h0 code.h1 code.h2 code.h3 code.h4 code.h5
    code.h7 code.h8 code.h9 code.h100 code.h101 g current
  have hslen : current.length≤3*n := (Exec.excluded_length s v c).trans hs
  have hpoly := Exec.polynomial_bound g current hslen he
  have hsCall : Eval p env1 (.call 5 [.var 1,.var 0,.var 4]) (stateVal (Exec.saturateC g current).1)
      (12+ts+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1)))) code.h5 hseval
  have hout : (Exec.shortChildC g s v c).1=(Exec.saturateC g current).1 := by
    rw [Exec.shortChildC_value,Exec.saturateC_result]
    rfl
  rw [hout]
  refine ⟨_,Eval.letE heCall hsCall,?_⟩
  have hbound := hS.trans (Nat.mul_le_mul_left (saturateFactor p n) hpoly)
  have hErase := Nat.mul_le_mul_left (eraseFactor p (n+3)) (show s.length+1≤3*n+1 by omega)
  unfold shortChildTime15
  omega

theorem keepTwo_execution15 (p : Program) (rs rl : Bool) (short long : Value)
    (c : Nat) (g state : Value) (v n : Nat) :
    BoundedRun p [boolVal rl,boolVal rs,long,short,.nat c,g,state,.nat v,.nat n] keepTwo15
      (twoValue15 rs rl short long) 100 := by
  let env := [boolVal rl,boolVal rs,long,short,.nat c,g,state,.nat v,.nat n]
  let tail := if rl then Value.nil else .pair long .nil
  have ht : BoundedRun p env keepTwoTail15 tail 20 := by
    cases rl with
    | false =>
      have hc : Eval p env (.var 0) (.nat 0) 1 := by simp only [env,boolVal]; exact Eval.var rfl
      have hp : Eval p env (.pair (.var 2) .nil) (.pair long .nil) 5 := Eval.pair (Eval.var rfl) (Eval.nil _)
      refine ⟨_,Eval.ite_zero (yes := .nil) hc hp,by norm_num⟩
    | true =>
      have hc : Eval p env (.var 0) (.nat 1) 1 := by simp only [env,boolVal]; exact Eval.var rfl
      refine ⟨_,Eval.ite_pos (no := .pair (.var 2) .nil) (by decide) hc (Eval.nil env),by norm_num⟩
  have hh : BoundedRun p (tail::env) keepTwoHead15 (twoValue15 rs rl short long) 20 := by
    cases rs with
    | false =>
      have hc : Eval p (tail::env) (.var 2) (.nat 0) 3 := by simp only [env,boolVal]; exact Eval.var rfl
      have hp : Eval p (tail::env) (.pair (.var 4) (.var 0)) (.pair short tail) 7 := Eval.pair (Eval.var rfl) (Eval.var rfl)
      exact ⟨_,Eval.ite_zero (yes := .var 0) hc hp,by norm_num⟩
    | true =>
      have hc : Eval p (tail::env) (.var 2) (.nat 1) 3 := by simp only [env,boolVal]; exact Eval.var rfl
      exact ⟨_,Eval.ite_pos (no := .pair (.var 4) (.var 0)) (by decide) hc (Eval.var (i := 0) rfl),by norm_num⟩
  obtain ⟨tt,ht,hT⟩ := ht
  obtain ⟨th,hh,hH⟩ := hh
  exact ⟨_,Eval.letE ht hh,by omega⟩

theorem rejection_execution_bound15 {n : Nat} (p : Program) (code : B2ChildCode15 p)
    (s : Exec.State n) (hs : s.length≤3*n) :
    BoundedRun p [stateVal s,.nat n] rejectBody (boolVal (Exec.rejectC s).1) (rejectionTime15 p n) := by
  obtain ⟨t,ht,hT⟩ := reject_source_execution p code.h0 code.h10 code.h11 code.h100 code.h101 s
  have hsource := (Exec.rejectC_spec s).2
  have hm : (Exec.rejectC s).2≤n*(9*n+14)+n+3 := by
    have h := Nat.mul_le_mul_left n (show 3*s.length+14≤9*n+14 by omega)
    omega
  exact ⟨t,ht,hT.trans (Nat.mul_le_mul_left (rejectFactor p n) hm)⟩

set_option maxHeartbeats 4000000 in
theorem b2Children_source_execution15 {n : Nat} (p : Program) (code : B2ChildCode15 p)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (v : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat n] b2ChildrenBody15
      (statesVal15 (Exec.b2ChildrenC g s v).1) (b2ChildrenTime15 p n) := by
  let c := (Exec.bestColorC g s v).1
  let short := (Exec.shortChildC g s v c).1
  let long := (Exec.childC g s v c).1
  let rs := (Exec.rejectC short).1
  let rl := (Exec.rejectC long).1
  let env0 := [edgesVal g,stateVal s,.nat v.val,.nat n]
  let envC := Value.nat c.val::env0
  let envS := stateVal short::envC
  let envL := stateVal long::envS
  let envRS := boolVal rs::envL
  obtain ⟨tc,hc,hC⟩ := bestColor_source_execution15 p code.h0 code.h14 code.h20 code.h25 code.h26
    code.h27 code.h28 code.h29 code.h30 code.h33 code.h34 code.h100 code.h101 g s hs he v
  have hcCall : Eval p env0 (.call 35 [.var 0,.var 1,.var 2,.var 3]) (.nat c.val) (15+tc+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil env0))))) code.h35 hc
  obtain ⟨ts,hshort,hS⟩ := shortChild_source_execution15 p code g s hs he v c
  have hsCall : Eval p envC (.call 39 [.var 1,.var 2,.pair (.var 3) (.var 0),.var 4]) (stateVal short)
      (21+ts+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons
      (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil envC))))) code.h39 hshort
  obtain ⟨tl,hlong,hL⟩ := child_source_execution p code.h0 code.h1 code.h2 code.h3 code.h4 code.h5
    code.h7 code.h8 code.h9 code.h16 code.h100 code.h101 g s v c
  have hlCall : Eval p envS (.call 17 [.var 2,.var 3,.pair (.var 4) (.var 1),.var 5]) (stateVal long)
      (26+tl+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons
      (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil envS))))) code.h17 hlong
  have hLpay : tl≤longChildTime15 p n := by
    have hbound := Exec.childC_bound g s v c hs he
    have hbound' : (Exec.childC g s v c).2≤18*n+Exec.polynomial n+2 := by omega
    exact hL.trans (Nat.mul_le_mul_left (childFactor p n) hbound')
  have hslen : short.length≤3*n := by
    dsimp only [short]
    rw [Exec.shortChildC_value]
    exact (Exec.saturate_spec g (Exec.excluded s v c)).2.2.1.trans ((Exec.excluded_length s v c).trans hs)
  have hllen : long.length≤3*n := by
    dsimp only [long]
    rw [Exec.childC_value]
    exact (Exec.saturate_spec g (Exec.assigned s v c)).2.2.1.trans ((Exec.assigned_length s v c).trans hs)
  obtain ⟨trs,hrs,hRS⟩ := rejection_execution_bound15 p code short hslen
  obtain ⟨trl,hrl,hRL⟩ := rejection_execution_bound15 p code long hllen
  have hrsCall : Eval p envL (.call 12 [.var 1,.var 6]) (boolVal rs) (12+trs+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envL))) code.h12 hrs
  have hrlCall : Eval p envRS (.call 12 [.var 1,.var 7]) (boolVal rl) (13+trl+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envRS))) code.h12 hrl
  obtain ⟨tf,hf,hF⟩ := keepTwo_execution15 p rs rl (stateVal short) (stateVal long) c.val
    (edgesVal g) (stateVal s) v.val n
  have hout : twoValue15 rs rl (stateVal short) (stateVal long)=statesVal15 (Exec.b2ChildrenC g s v).1 := by
    simp only [Exec.b2ChildrenC,Costed.filterM_value]
    change twoValue15 rs rl (stateVal short) (stateVal long)=statesVal15 ([short,long].filter (fun t => !(Exec.rejectC t).1))
    cases hRSval : (Exec.rejectC short).1 <;> cases hRLval : (Exec.rejectC long).1 <;>
      simp [statesVal15,twoValue15,List.filter_cons,rs,rl,hRSval,hRLval,listVal]
  rw [hout] at hf
  have hall := Eval.letE hcCall (Eval.letE hsCall (Eval.letE hlCall (Eval.letE hrsCall (Eval.letE hrlCall hf))))
  refine ⟨15+tc+p.length+1+(21+ts+p.length+1+(26+tl+p.length+1+
    (12+trs+p.length+1+(13+trl+p.length+1+tf+1)+1)+1)+1)+1,?_,?_⟩
  · exact hall
  · unfold b2ChildrenTime15
    omega

theorem shortChildTime_polynomial15 (p : Program) (n : Nat) :
    shortChildTime15 p n≤1000000000000*(p.length+1)*(n+5)^11 := by
  have hf := saturateFactor_polynomial p n
  have hs := source_propagation_polynomial n
  have hm : shortChildTime15 p n≤eraseFactor p (n+3)*(3*n+1)+
      100000*(p.length+1)*(n+5)^5*(1000*(n+5)^5)+3*p.length+100 := by
    unfold shortChildTime15
    gcongr
  apply hm.trans
  unfold eraseFactor memFactor eqBudget
  ring_nf
  omega

theorem longChildTime_polynomial15 (p : Program) (n : Nat) :
    longChildTime15 p n≤1000000000000*(p.length+1)*(n+5)^11 := by
  have hf := childFactor_polynomial p n
  have hs := source_propagation_polynomial n
  have hm : longChildTime15 p n≤1000000*(p.length+1)*(n+5)^5*(18*n+1000*(n+5)^5+2) := by
    unfold longChildTime15
    gcongr
  apply hm.trans
  ring_nf
  omega

theorem rejectionTime_polynomial15 (p : Program) (n : Nat) :
    rejectionTime15 p n≤10000000000*(p.length+1)*(n+5)^11 := by
  have hr := Arithmetic.rangeTime_bound p n
  have hm : rejectionTime15 p n≤
      ((n+1)^2*(3*p.length+50+2*Arithmetic.scalarCeiling n)+emptyScanFactor p (n+3)+6*p.length+100)*
        (n*(9*n+14)+n+3) := by
    unfold rejectionTime15 rejectFactor
    gcongr
  apply hm.trans
  unfold emptyScanFactor emptyAtFactor memFactor eqBudget Arithmetic.scalarCeiling
  ring_nf
  omega

theorem b2ChildrenTime_polynomial15 (p : Program) (n : Nat) :
    b2ChildrenTime15 p n≤100000000000000*(p.length+1)*(n+5)^12 := by
  have hc := bestColorTime_polynomial15 p n
  have hs := shortChildTime_polynomial15 p n
  have hl := longChildTime_polynomial15 p n
  have hr := rejectionTime_polynomial15 p n
  have hm : b2ChildrenTime15 p n≤100000000000*(p.length+1)*(n+5)^11+
      1000000000000*(p.length+1)*(n+5)^11+1000000000000*(p.length+1)*(n+5)^11+
      2*(10000000000*(p.length+1)*(n+5)^11)+10*p.length+500 := by
    unfold b2ChildrenTime15
    gcongr
  apply hm.trans
  ring_nf
  omega

theorem b2Children_counter_overhead15 {n : Nat} (p : Program) (code : B2ChildCode15 p)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (v : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat n] b2ChildrenBody15
      (statesVal15 (Exec.b2ChildrenC g s v).1)
      (100000000000000*(p.length+1)*(n+5)^12*(Exec.b2ChildrenC g s v).2) := by
  obtain ⟨t,ht,hT⟩ := b2Children_source_execution15 p code g s hs he v
  have hp : 1≤(Exec.b2ChildrenC g s v).2 := by simp only [Exec.b2ChildrenC]; omega
  have hm := Nat.mul_le_mul_left (100000000000000*(p.length+1)*(n+5)^12) hp
  exact ⟨t,ht,(hT.trans (b2ChildrenTime_polynomial15 p n)).trans (by simpa only [Nat.mul_one] using hm)⟩

-- The B1 source branch projects its color/state records to states. This
-- procedure executes that projection and its list allocation explicitly.
def b1StatesBody15 : Expr := .ite (.isnil (.var 0)) .nil
  (.letE (.call 41 [.snd (.var 0)]) (.pair (.snd (.fst (.var 1))) (.var 0)))

theorem b1States_execution15 {n : Nat} (p : Program) (h41 : lookup p 41=some b1StatesBody15)
    (xs : List (Color×Exec.State n)) :
    BoundedRun p [branchesVal xs] b1StatesBody15 (statesVal15 (xs.map Prod.snd))
      ((p.length+30)*(xs.length+1)) := by
  induction xs with
  | nil =>
    refine ⟨5,?_,?_⟩
    · have hn : Eval p [.nil] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
      simpa [b1StatesBody15,statesVal15,branchesVal,listVal,Nat.size_one] using Eval.ite_pos
        (no := .letE (.call 41 [.snd (.var 0)]) (.pair (.snd (.fst (.var 1))) (.var 0))) (by decide) hn (Eval.nil _)
    · simp
  | cons x xs ih =>
    obtain ⟨t,ht,hT⟩ := ih
    let env0 := [branchesVal (x::xs)]
    let env1 := statesVal15 (xs.map Prod.snd)::env0
    have hr : Eval p env0 (.call 41 [.snd (.var 0)]) (statesVal15 (xs.map Prod.snd)) (4+t+p.length+1) :=
      Eval.call (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil env0)) h41 ht
    have hs : Eval p env1 (.pair (.snd (.fst (.var 1))) (.var 0))
        (.pair (stateVal x.2) (statesVal15 (xs.map Prod.snd))) 6 :=
      Eval.pair (Eval.snd (Eval.fst (Eval.var rfl))) (Eval.var rfl)
    have hn : Eval p env0 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hr hs)
    refine ⟨2+(4+t+p.length+1+6+1)+1,?_,?_⟩
    · simpa only [b1StatesBody15,statesVal15,List.map_cons,listVal,List.foldr_cons] using hall
    · simp only [List.length_cons]
      nlinarith

end SmallDiameterColoring.SIM14.Propagation
