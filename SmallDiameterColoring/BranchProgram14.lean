import SmallDiameterColoring.MeasureProgram14
import SmallDiameterColoring.OperationalRules09

namespace SmallDiameterColoring.SIM14.Propagation

def rawKeep (query item : Nat × Nat) : Bool := decide (item.1=query.1 → item.2=query.2)
def rawAssigned (query : Nat × Nat) (state : List (Nat × Nat)) : List (Nat × Nat) :=
  state.filter (rawKeep query)
def assignedColorEq : Expr := .bin .eq (.snd (.fst (.var 1))) (.snd (.var 0))
def assignedKeep : Expr := .ite (.bin .eq (.fst (.fst (.var 1))) (.fst (.var 0))) assignedColorEq (.lit 1)
def assignedFinish : Expr := .ite (.var 1) (.pair (.fst (.var 3)) (.var 0)) (.var 0)
def assignedNonempty : Expr := .letE assignedKeep (.letE (.call 16 [.var 1,.snd (.var 2)]) assignedFinish)
def assignedBody : Expr := .ite (.isnil (.var 1)) .nil assignedNonempty
def assignedFactor (p : Program) (B : Nat) : Nat := 2*eqBudget B+p.length+100

theorem assignedKeep_execution (p : Program) (query item : Nat × Nat) (tail : List (Nat × Nat))
    (B : Nat) (hq : query.1≤B ∧ query.2≤B) (hi : item.1≤B ∧ item.2≤B) :
    BoundedRun p [pairVal query,pairsVal (item::tail)] assignedKeep (boolVal (rawKeep query item))
      (2*eqBudget B+20) := by
  let env := [pairVal query,pairsVal (item::tail)]
  have hv : Eval p env (.bin .eq (.fst (.fst (.var 1))) (.fst (.var 0)))
      (.nat (evalOp .eq item.1 query.1)) (6+scalarCost .eq item.1 query.1) :=
    Eval.bin .eq (Eval.fst (Eval.fst (Eval.var rfl))) (Eval.fst (Eval.var rfl))
  have hc : Eval p env assignedColorEq (boolVal (decide (item.2=query.2)))
      (6+scalarCost .eq item.2 query.2) := by
    simpa [assignedColorEq,evalOp,boolVal] using
      Eval.bin .eq (Eval.snd (Eval.fst (Eval.var (p := p) (env := env) (i := 1) rfl)))
        (Eval.snd (Eval.var rfl))
  have hV := eq_scalar_bound item.1 query.1 B hi.1 hq.1
  have hC := eq_scalar_bound item.2 query.2 B hi.2 hq.2
  by_cases he : item.1=query.1
  · rw [show evalOp .eq item.1 query.1=1 by simp [evalOp,he]] at hv
    have hall := Eval.ite_pos (no := .lit 1) (by decide) hv hc
    have hout : boolVal (rawKeep query item)=boolVal (decide (item.2=query.2)) := by simp [rawKeep,he]
    rw [hout]
    refine ⟨6+scalarCost .eq item.1 query.1+(6+scalarCost .eq item.2 query.2)+Nat.size 1+1,hall,?_⟩
    simp only [Nat.size_one]
    omega
  · rw [show evalOp .eq item.1 query.1=0 by simp [evalOp,he]] at hv
    have hall := Eval.ite_zero (yes := assignedColorEq) hv (Eval.lit env 1)
    have hout : boolVal (rawKeep query item)=.nat 1 := by simp [rawKeep,he,boolVal]
    rw [hout]
    refine ⟨6+scalarCost .eq item.1 query.1+(Nat.size 1+1)+1,hall,?_⟩
    simp only [Nat.size_one]
    omega

theorem assigned_body_execution (p : Program) (h16 : lookup p 16=some assignedBody)
    (query : Nat × Nat) (state : List (Nat × Nat)) (B : Nat)
    (hq : query.1≤B ∧ query.2≤B) (hs : ∀x∈state,x.1≤B ∧ x.2≤B) :
    BoundedRun p [pairVal query,pairsVal state] assignedBody (pairsVal (rawAssigned query state))
      (assignedFactor p B*(state.length+1)) := by
  induction state with
  | nil =>
    have hn : Eval p [pairVal query,pairsVal []] (.isnil (.var 1)) (.nat 1) 3 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨6,?_,?_⟩
    · simpa [assignedBody,rawAssigned,Nat.size_one] using
        Eval.ite_pos (no := assignedNonempty) (by decide) hn (Eval.nil _)
    · simp [assignedFactor]
  | cons x xs ih =>
    obtain ⟨tr,hr,hR⟩ := ih (by intro y hy; exact hs y (by simp [hy]))
    obtain ⟨tk,hk,hK⟩ := assignedKeep_execution p query x xs B hq (hs x (by simp))
    let env0 := [pairVal query,pairsVal (x::xs)]
    let envK := boolVal (rawKeep query x)::env0
    let envR := pairsVal (rawAssigned query xs)::envK
    have hrCall : Eval p envK (.call 16 [.var 1,.snd (.var 2)]) (pairsVal (rawAssigned query xs))
        (9+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil envK))) h16 hr
    have hn : Eval p env0 (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    cases he : rawKeep query x with
    | false =>
      have hflag : Eval p envR (.var 1) (.nat 0) 2 := by
        simpa only [envR,envK,he,boolVal,Bool.false_eq_true,ite_false] using
          (Eval.var (p := p) (env := envR) (i := 1) (v := boolVal (rawKeep query x)) rfl)
      have hfinish := Eval.ite_zero (yes := .pair (.fst (.var 3)) (.var 0)) hflag
        (Eval.var (env := envR) (i := 0) rfl)
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hk (Eval.letE hrCall hfinish))
      refine ⟨3+(tk+(9+tr+p.length+1+(2+1+1)+1)+1)+1,?_,?_⟩
      · simpa only [assignedBody,assignedNonempty,assignedFinish,rawAssigned,List.filter_cons,he,Bool.false_eq_true,ite_false] using hall
      · simp only [List.length_cons]
        unfold assignedFactor at *
        nlinarith
    | true =>
      have hflag : Eval p envR (.var 1) (.nat 1) 2 := by
        simpa only [envR,envK,he,boolVal,ite_true] using
          (Eval.var (p := p) (env := envR) (i := 1) (v := boolVal (rawKeep query x)) rfl)
      have hcons : Eval p envR (.pair (.fst (.var 3)) (.var 0)) (pairsVal (x::rawAssigned query xs)) 7 :=
        Eval.pair (Eval.fst (Eval.var rfl)) (Eval.var rfl)
      have hfinish := Eval.ite_pos (no := .var 0) (by decide) hflag hcons
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hk (Eval.letE hrCall hfinish))
      refine ⟨3+(tk+(9+tr+p.length+1+(2+7+Nat.size 1+1)+1)+1)+1,?_,?_⟩
      · simpa only [assignedBody,assignedNonempty,assignedFinish,rawAssigned,List.filter_cons,he,ite_true] using hall
      · simp only [List.length_cons,Nat.size_one]
        unfold assignedFactor at *
        nlinarith

theorem rawAssigned_source {n : Nat} (s : Exec.State n) (v : Fin n) (c : Color) :
    rawAssigned (indexPair (v,c)) (s.map indexPair)=(Exec.assigned s v c).map indexPair := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hkeep : rawKeep (indexPair (v,c)) (indexPair x)=decide (x.1=v → x.2=c) := by
      simp [rawKeep,indexPair,Fin.ext_iff]
    simp only [rawAssigned,Exec.assigned,List.map_cons,List.filter_cons] at ih ⊢
    rw [hkeep]
    cases h : decide (x.1=v → x.2=c) <;> simp only [h,Bool.false_eq_true,ite_false,ite_true,List.map_cons,ih]

theorem assigned_source_execution {n : Nat} (p : Program) (h16 : lookup p 16=some assignedBody)
    (s : Exec.State n) (v : Fin n) (c : Color) :
    BoundedRun p [pairVal (indexPair (v,c)),stateVal s] assignedBody (stateVal (Exec.assigned s v c))
      (assignedFactor p (n+3)*(s.length+1)) := by
  have hs : ∀x∈s.map indexPair,x.1≤n+3 ∧ x.2≤n+3 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    simp only [indexPair]
    omega
  have hv := v.isLt
  have hc := c.isLt
  have h := assigned_body_execution p h16 (indexPair (v,c)) (s.map indexPair) (n+3)
    (by simp only [indexPair]; omega) hs
  rw [rawAssigned_source,List.length_map] at h
  exact h

def childBody : Expr := .letE (.call 16 [.var 2,.var 1]) (.call 5 [.var 1,.var 0,.var 4])
def childFactor (p : Program) (n : Nat) : Nat := assignedFactor p (n+3)+saturateFactor p n+2*p.length+100

private theorem assignment_filter_counter {n : Nat} (s : Exec.State n) (u : Fin n) (c : Color) :
    (Costed.filterM (fun p => (decide (p.1=u → p.2=c),2)) s).2=6*s.length+1 := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [Costed.filterM,Costed.filterMapM,List.length_cons] at ih ⊢; omega

theorem child_source_execution {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (h1 : lookup p 1=some eligibleBody)
    (h2 : lookup p 2=some findBody) (h3 : lookup p 3=some eraseBody)
    (h4 : lookup p 4=some movesBody) (h5 : lookup p 5=some saturateBody)
    (h7 : lookup p 7=some moveTargetsBody) (h8 : lookup p 8=some moveColorsBody)
    (h9 : lookup p 9=some moveOriginsBody) (h16 : lookup p 16=some assignedBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (u : Fin n) (c : Color) :
    BoundedRun p [edgesVal g,stateVal s,pairVal (indexPair (u,c)),.nat n] childBody
      (stateVal (Exec.childC g s u c).1) (childFactor p n*(Exec.childC g s u c).2) := by
  let env0 := [edgesVal g,stateVal s,pairVal (indexPair (u,c)),.nat n]
  let env1 := stateVal (Exec.assigned s u c)::env0
  obtain ⟨ta,ha,hA⟩ := assigned_source_execution p h16 s u c
  have haCall : Eval p env0 (.call 16 [.var 2,.var 1]) (stateVal (Exec.assigned s u c)) (8+ta+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env0))) h16 ha
  obtain ⟨ts,hs,hS⟩ := saturate_source_execution p h0 h1 h2 h3 h4 h5 h7 h8 h9 h100 h101 g (Exec.assigned s u c)
  have hsCall : Eval p env1 (.call 5 [.var 1,.var 0,.var 4])
      (stateVal (Exec.saturateC g (Exec.assigned s u c)).1) (12+ts+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil env1)))) h5 hs
  have hall := Eval.letE haCall hsCall
  have hfilter : (Costed.filterM (fun p : Fin n×Color => (decide (p.1=u → p.2=c),2)) s).1=Exec.assigned s u c := by
    rw [Costed.filterM_value]
    rfl
  have hsource : Exec.childC g s u c=
      ((Exec.saturateC g (Exec.assigned s u c)).1,6*s.length+1+(Exec.saturateC g (Exec.assigned s u c)).2+1) := by
    simp only [Exec.childC,hfilter,assignment_filter_counter]
  simp only [hsource]
  refine ⟨8+ta+p.length+1+(12+ts+p.length+1)+1,?_,?_⟩
  · simpa only [childBody] using hall
  · unfold childFactor
    nlinarith

theorem childFactor_polynomial (p : Program) (n : Nat) :
    childFactor p n≤1000000*(p.length+1)*(n+5)^5 := by
  have hs := saturateFactor_polynomial p n
  unfold childFactor assignedFactor eqBudget
  ring_nf at hs ⊢
  omega

def sourceB1Trial {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (u : Fin n) (c : Color) :
    Costed.Run (Option (Color × Exec.State n)) :=
  let m := Exec.memC (u,c) s
  if m.1 then
    let t := Exec.childC g s u c
    let e := Exec.rejectC t.1
    (if e.1 then none else some (c,t.1),m.2+t.2+e.2+3)
  else (none,m.2+1)
def sourceB1Scan {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (u : Fin n) (cs : List Color) :=
  Costed.filterMapM (sourceB1Trial g s u) cs
def branchPairVal {n : Nat} (x : Color × Exec.State n) : Value := .pair (.nat x.1.val) (stateVal x.2)
def branchesVal {n : Nat} (xs : List (Color × Exec.State n)) : Value := listVal (xs.map branchPairVal)

def b1TailPresent : Expr := .call 19 [.var 4,.var 5,.var 6,.snd (.var 7),.var 8]
def b1AfterTail : Expr := .ite (.var 1) (.var 0) (.pair (.pair (.var 4) (.var 2)) (.var 0))
def b1Present : Expr :=
  .letE (.call 17 [.var 2,.var 3,.pair (.var 4) (.var 1),.var 6])
    (.letE (.call 12 [.var 0,.var 7]) (.letE b1TailPresent b1AfterTail))
def b1Missing : Expr := .call 19 [.var 2,.var 3,.var 4,.snd (.var 5),.var 6]
def b1MemberCase : Expr := .ite (.var 0) b1Present b1Missing
def b1Nonempty : Expr := .letE (.fst (.var 3))
  (.letE (.call 0 [.pair (.var 3) (.var 0),.var 2]) b1MemberCase)
def b1TrialsBody : Expr := .ite (.isnil (.var 3)) .nil b1Nonempty
def b1ChildrenBody : Expr := .letE (.call 101 [.lit 3]) (.call 19 [.var 1,.var 2,.var 3,.var 0,.var 4])
def b1TrialsFactor (p : Program) (n : Nat) : Nat :=
  memFactor p (n+3)+childFactor p n+rejectFactor p n+20*p.length+1000

set_option maxHeartbeats 2000000 in
theorem b1Trials_source_execution {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (h1 : lookup p 1=some eligibleBody)
    (h2 : lookup p 2=some findBody) (h3 : lookup p 3=some eraseBody)
    (h4 : lookup p 4=some movesBody) (h5 : lookup p 5=some saturateBody)
    (h7 : lookup p 7=some moveTargetsBody) (h8 : lookup p 8=some moveColorsBody)
    (h9 : lookup p 9=some moveOriginsBody) (h10 : lookup p 10=some emptyAtBody)
    (h11 : lookup p 11=some emptyScanBody) (h12 : lookup p 12=some rejectBody)
    (h16 : lookup p 16=some assignedBody) (h17 : lookup p 17=some childBody)
    (h19 : lookup p 19=some b1TrialsBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (u : Fin n) (cs : List Color) :
    BoundedRun p [edgesVal g,stateVal s,.nat u.val,natsVal (cs.map Fin.val),.nat n]
      b1TrialsBody (branchesVal (sourceB1Scan g s u cs).1)
      (b1TrialsFactor p n*(sourceB1Scan g s u cs).2) := by
  induction cs with
  | nil =>
    have hn : Eval p [edgesVal g,stateVal s,.nat u.val,natsVal [],.nat n]
        (.isnil (.var 3)) (.nat 1) 5 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨8,?_,?_⟩
    · simpa [b1TrialsBody,sourceB1Scan,Costed.filterMapM,branchesVal,listVal,Nat.size_one] using
        Eval.ite_pos (no := b1Nonempty) (by decide) hn (Eval.nil _)
    · simp [b1TrialsFactor,sourceB1Scan,Costed.filterMapM]
  | cons c cs ih =>
    obtain ⟨tt,ht,hT⟩ := ih
    let colors := natsVal ((c::cs).map Fin.val)
    let env0 := [edgesVal g,stateVal s,.nat u.val,colors,.nat n]
    let envC := Value.nat c.val::env0
    have hcHead : Eval p env0 (.fst (.var 3)) (.nat c.val) 5 := Eval.fst (Eval.var rfl)
    have hn : Eval p env0 (.isnil (.var 3)) (.nat 0) 5 := Eval.isnil_pair (Eval.var rfl)
    have hState : ∀x∈s.map indexPair,x.1≤n+3 ∧ x.2≤n+3 := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      have h1 := a.1.isLt
      have h2 := a.2.isLt
      simp only [indexPair]
      omega
    have hu := u.isLt
    have hc := c.isLt
    obtain ⟨tm,hm,hM⟩ := memPair_body_execution p h0 (indexPair (u,c)) (s.map indexPair) (n+3)
      (by simp only [indexPair]; omega) hState
    rw [memC_indexPair] at hm hM
    have hmCall : Eval p envC (.call 0 [.pair (.var 3) (.var 0),.var 2])
        (boolVal (Exec.memC (u,c) s).1) (12+tm+p.length+1) :=
      Eval.call (Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl))
        (Evals.cons (Eval.var rfl) (Evals.nil envC))) h0 hm
    cases hmember : (Exec.memC (u,c) s).1 with
    | false =>
      simp only [hmember,boolVal,Bool.false_eq_true,ite_false] at hmCall
      let envM := Value.nat 0::envC
      have htCall : Eval p envM b1Missing (branchesVal (sourceB1Scan g s u cs).1) (32+tt+p.length+1) :=
        Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl))
            (Evals.cons (Eval.var rfl) (Evals.nil envM)))))) h19 ht
      have hCase := Eval.ite_zero (yes := b1Present) (Eval.var (p := p) (env := envM) (i := 0) rfl) htCall
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hcHead (Eval.letE hmCall hCase))
      have hsource : sourceB1Scan g s u (c::cs)=
          ((sourceB1Scan g s u cs).1,(Exec.memC (u,c) s).2+1+(sourceB1Scan g s u cs).2+3) := by
        simp only [sourceB1Scan,Costed.filterMapM,sourceB1Trial,hmember,Bool.false_eq_true,ite_false]
      simp only [hsource]
      refine ⟨5+(5+(12+tm+p.length+1+(1+(32+tt+p.length+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [b1TrialsBody,b1Nonempty,b1MemberCase] using hall
      · unfold b1TrialsFactor at *
        nlinarith
    | true =>
      simp only [hmember,boolVal,ite_true] at hmCall
      let envM := Value.nat 1::envC
      obtain ⟨tc,hcEval,hC⟩ := child_source_execution p h0 h1 h2 h3 h4 h5 h7 h8 h9 h16 h100 h101 g s u c
      have hcCall : Eval p envM (.call 17 [.var 2,.var 3,.pair (.var 4) (.var 1),.var 6])
          (stateVal (Exec.childC g s u c).1) (27+tc+p.length+1) :=
        Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl))
            (Evals.cons (Eval.var rfl) (Evals.nil envM))))) h17 hcEval
      let envChild := stateVal (Exec.childC g s u c).1::envM
      obtain ⟨te,heEval,hE⟩ := reject_source_execution p h0 h10 h11 h100 h101 (Exec.childC g s u c).1
      have heCall : Eval p envChild (.call 12 [.var 0,.var 7]) (boolVal (Exec.rejectC (Exec.childC g s u c).1).1)
          (12+te+p.length+1) :=
        Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envChild))) h12 heEval
      cases hreject : (Exec.rejectC (Exec.childC g s u c).1).1 with
      | true =>
        simp only [hreject,boolVal,ite_true] at heCall
        let envR := Value.nat 1::envChild
        let envT := branchesVal (sourceB1Scan g s u cs).1::envR
        have htCall : Eval p envR b1TailPresent (branchesVal (sourceB1Scan g s u cs).1) (42+tt+p.length+1) :=
          Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
            (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl))
              (Evals.cons (Eval.var rfl) (Evals.nil envR)))))) h19 ht
        have hAfter := Eval.ite_pos (no := .pair (.pair (.var 4) (.var 2)) (.var 0)) (by decide)
          (Eval.var (p := p) (env := envT) (i := 1) rfl) (Eval.var (env := envT) (i := 0) rfl)
        have hPresent := Eval.letE hcCall (Eval.letE heCall (Eval.letE htCall hAfter))
        have hCase := Eval.ite_pos (no := b1Missing) (by decide) (Eval.var (p := p) (env := envM) (i := 0) rfl) hPresent
        have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hcHead (Eval.letE hmCall hCase))
        have hsource : sourceB1Scan g s u (c::cs)=
            ((sourceB1Scan g s u cs).1,(Exec.memC (u,c) s).2+(Exec.childC g s u c).2+
              (Exec.rejectC (Exec.childC g s u c).1).2+3+(sourceB1Scan g s u cs).2+3) := by
          simp only [sourceB1Scan,Costed.filterMapM,sourceB1Trial,hmember,hreject,ite_true]
        simp only [hsource]
        refine ⟨5+(5+(12+tm+p.length+1+(1+(27+tc+p.length+1+
          (12+te+p.length+1+(42+tt+p.length+1+(2+1+Nat.size 1+1)+1)+1)+1)+Nat.size 1+1)+1)+1)+1,?_,?_⟩
        · simpa only [b1TrialsBody,b1Nonempty,b1MemberCase,b1Present,b1AfterTail] using hall
        · simp only [Nat.size_one]
          unfold b1TrialsFactor at *
          nlinarith
      | false =>
        simp only [hreject,boolVal,Bool.false_eq_true,ite_false] at heCall
        let envR := Value.nat 0::envChild
        let envT := branchesVal (sourceB1Scan g s u cs).1::envR
        have htCall : Eval p envR b1TailPresent (branchesVal (sourceB1Scan g s u cs).1) (42+tt+p.length+1) :=
          Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
            (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl))
              (Evals.cons (Eval.var rfl) (Evals.nil envR)))))) h19 ht
        have hCons : Eval p envT (.pair (.pair (.var 4) (.var 2)) (.var 0))
            (branchesVal ((c,(Exec.childC g s u c).1)::(sourceB1Scan g s u cs).1)) 11 :=
          Eval.pair (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Eval.var rfl)
        have hAfter := Eval.ite_zero (yes := .var 0) (Eval.var (p := p) (env := envT) (i := 1) rfl) hCons
        have hPresent := Eval.letE hcCall (Eval.letE heCall (Eval.letE htCall hAfter))
        have hCase := Eval.ite_pos (no := b1Missing) (by decide) (Eval.var (p := p) (env := envM) (i := 0) rfl) hPresent
        have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hcHead (Eval.letE hmCall hCase))
        have hsource : sourceB1Scan g s u (c::cs)=
            ((c,(Exec.childC g s u c).1)::(sourceB1Scan g s u cs).1,
              (Exec.memC (u,c) s).2+(Exec.childC g s u c).2+
              (Exec.rejectC (Exec.childC g s u c).1).2+3+(sourceB1Scan g s u cs).2+3) := by
          simp only [sourceB1Scan,Costed.filterMapM,sourceB1Trial,hmember,hreject,ite_true,Bool.false_eq_true,ite_false]
        simp only [hsource]
        refine ⟨5+(5+(12+tm+p.length+1+(1+(27+tc+p.length+1+
          (12+te+p.length+1+(42+tt+p.length+1+(2+11+1)+1)+1)+1)+Nat.size 1+1)+1)+1)+1,?_,?_⟩
        · simpa only [b1TrialsBody,b1Nonempty,b1MemberCase,b1Present,b1AfterTail] using hall
        · simp only [Nat.size_one]
          unfold b1TrialsFactor at *
          nlinarith

def b1Factor (p : Program) (n : Nat) : Nat := b1TrialsFactor p n+Arithmetic.rangeTime p 3+10*p.length+100

theorem b1Children_source_execution {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (h1 : lookup p 1=some eligibleBody)
    (h2 : lookup p 2=some findBody) (h3 : lookup p 3=some eraseBody)
    (h4 : lookup p 4=some movesBody) (h5 : lookup p 5=some saturateBody)
    (h7 : lookup p 7=some moveTargetsBody) (h8 : lookup p 8=some moveColorsBody)
    (h9 : lookup p 9=some moveOriginsBody) (h10 : lookup p 10=some emptyAtBody)
    (h11 : lookup p 11=some emptyScanBody) (h12 : lookup p 12=some rejectBody)
    (h16 : lookup p 16=some assignedBody) (h17 : lookup p 17=some childBody)
    (h19 : lookup p 19=some b1TrialsBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (u : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat u.val,.nat n] b1ChildrenBody
      (branchesVal (Exec.b1ChildrenC g s u).1) (b1Factor p n*(Exec.b1ChildrenC g s u).2) := by
  let env0 := [edgesVal g,stateVal s,.nat u.val,.nat n]
  let env1 := natsVal (List.range 3)::env0
  have hrBody := Arithmetic.range_body_execution p h100 h101 3
  have hrCall : Eval p env0 (.call 101 [.lit 3]) (natsVal (List.range 3))
      (5+Arithmetic.rangeTime p 3+p.length+1) := by
    have hLit : Eval p env0 (.lit 3) (.nat 3) 3 := by
      have hsize : Nat.size 3=2 := by
        change Nat.size (Nat.bit true 1)=2
        rw [Nat.size_bit (by decide),Nat.size_one]
      simpa only [hsize] using Eval.lit (p := p) env0 3
    exact Eval.call (Evals.cons hLit (Evals.nil env0)) h101 hrBody
  obtain ⟨tt,ht,hT⟩ := b1Trials_source_execution p h0 h1 h2 h3 h4 h5 h7 h8 h9 h10 h11 h12 h16 h17 h19 h100 h101
    g s u (List.finRange 3)
  rw [List.map_coe_finRange] at ht
  have htCall : Eval p env1 (.call 19 [.var 1,.var 2,.var 3,.var 0,.var 4])
      (branchesVal (sourceB1Scan g s u (List.finRange 3)).1) (21+tt+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.nil env1)))))) h19 ht
  have hall := Eval.letE hrCall htCall
  have hsource : Exec.b1ChildrenC g s u=
      ((sourceB1Scan g s u (List.finRange 3)).1,4+(sourceB1Scan g s u (List.finRange 3)).2+1) := by
    simp only [Exec.b1ChildrenC,(Exec.ofFnC_spec _).1,(Exec.ofFnC_spec _).2,sourceB1Scan]
    rfl
  simp only [hsource]
  refine ⟨5+Arithmetic.rangeTime p 3+p.length+1+(21+tt+p.length+1)+1,?_,?_⟩
  · simpa only [b1ChildrenBody] using hall
  · unfold b1Factor
    nlinarith

theorem b1Factor_polynomial (p : Program) (n : Nat) :
    b1Factor p n≤100000000*(p.length+1)*(n+5)^5 := by
  have hc := childFactor_polynomial p n
  have hr := Arithmetic.rangeTime_bound p n
  have hthree := Arithmetic.rangeTime_bound p 3
  unfold b1Factor b1TrialsFactor rejectFactor emptyScanFactor emptyAtFactor memFactor eqBudget
  unfold Arithmetic.scalarCeiling at hr
  norm_num [Arithmetic.scalarCeiling] at hthree
  ring_nf at hc hr hthree ⊢
  omega

theorem source_b1Budget_polynomial (n : Nat) : Exec.b1Budget n≤10000*(n+5)^5 := by
  unfold Exec.b1Budget Exec.polynomial Exec.roundBudget Exec.generation
  ring_nf
  omega

theorem b1Children_operational_polynomial {n : Nat} (p : Program)
    (h0 : lookup p 0=some memPairBody) (h1 : lookup p 1=some eligibleBody)
    (h2 : lookup p 2=some findBody) (h3 : lookup p 3=some eraseBody)
    (h4 : lookup p 4=some movesBody) (h5 : lookup p 5=some saturateBody)
    (h7 : lookup p 7=some moveTargetsBody) (h8 : lookup p 8=some moveColorsBody)
    (h9 : lookup p 9=some moveOriginsBody) (h10 : lookup p 10=some emptyAtBody)
    (h11 : lookup p 11=some emptyScanBody) (h12 : lookup p 12=some rejectBody)
    (h16 : lookup p 16=some assignedBody) (h17 : lookup p 17=some childBody)
    (h19 : lookup p 19=some b1TrialsBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (u : Fin n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    ∃ ticks, Eval p [edgesVal g,stateVal s,.nat u.val,.nat n] b1ChildrenBody
      (branchesVal (Exec.b1ChildrenC g s u).1) ticks ∧
      ticks≤1000000000000*(p.length+1)*(n+5)^10 := by
  obtain ⟨t,ht,hT⟩ := b1Children_source_execution p h0 h1 h2 h3 h4 h5 h7 h8 h9 h10 h11 h12 h16 h17 h19 h100 h101 g s u
  refine ⟨t,ht,?_⟩
  calc
    t≤b1Factor p n*(Exec.b1ChildrenC g s u).2 := hT
    _≤(100000000*(p.length+1)*(n+5)^5)*(10000*(n+5)^5) :=
      Nat.mul_le_mul (b1Factor_polynomial p n)
        ((Exec.b1ChildrenC_bound g s u hs he).trans (source_b1Budget_polynomial n))
    _=1000000000000*(p.length+1)*(n+5)^10 := by ring

end SmallDiameterColoring.SIM14.Propagation
