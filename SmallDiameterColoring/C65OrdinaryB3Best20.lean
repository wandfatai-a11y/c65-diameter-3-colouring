import SmallDiameterColoring.C65OrdinaryB3Counts20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem hits3_time_polynomial20 (p : Program) (n L : Nat) (hL : L≤3*n) :
    hits3Time20 p n L≤1000000000000000000*(p.length+1)*(n+5)^12 := by
  have range := Arithmetic.rangeTime_bound p n
  have hit := hit3_time_polynomial20 p n L hL
  have formula : hits3Time20 p n L=Arithmetic.rangeTime p n+
      (hit3Time20 p n L+5*p.length+134)*(5*n+1)+lengthFactor p n*(n+1)+4*p.length+80 := by
    unfold hits3Time20 hitTargetCountTime20 hitTargetFilterTime20 loopFactor
    ring
  rw [formula]
  calc
    _≤(n+1)^2*(3*p.length+50+2*Arithmetic.scalarCeiling n)+
      (1000000000000000*(p.length+1)*(n+5)^10+5*p.length+134)*(5*n+1)+
      lengthFactor p n*(n+1)+4*p.length+80 := by gcongr
    _≤1000000000000000000*(p.length+1)*(n+5)^12 := by
      unfold lengthFactor Arithmetic.scalarCeiling
      generalize p.length=P
      ring_nf
      omega

def b3BestBody20 : Expr :=
  .letE (.call 9321 [.var 0,.var 1,.var 2,.lit 0,.var 3])
    (.letE (.call 9321 [.var 1,.var 2,.var 3,.lit 1,.var 4])
      (.letE (.call 9321 [.var 2,.var 3,.var 4,.lit 2,.var 5]) bestChecks15))

def b3BestTime20 (p : Program) (n L : Nat) : Nat :=
  3*hits3Time20 p n L+3*Arithmetic.scalarCeiling (n+3)+3*p.length+200

theorem b3_best_execution20 {n : Nat} (p : Program) (code : ServesCode20 p)
    (ha : lookup p 9318=some hitTargetBody20) (hf : lookup p 9319=some hitTargetFilterBody20)
    (hlength : lookup p 287=some lengthBody) (hc : lookup p 9320=some hitTargetCountBody20)
    (hh : lookup p 9321=some hits3Body20) (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,.nat n] b3BestBody20
      (.nat (bestColor3 G s v).val) (b3BestTime20 p n s.length) := by
  let a := hits3 G s v 0
  let b := hits3 G s v 1
  let c := hits3 G s v 2
  let env := [edgesVal G,stateVal s,.nat v.val,.nat n]
  let envA := Value.nat a::env
  let envB := Value.nat b::envA
  let envC := Value.nat c::envB
  obtain ⟨ta,ea,hA⟩ := hits3_execution20 p code ha hf hlength hc G s hs he v 0
  obtain ⟨tb,eb,hB⟩ := hits3_execution20 p code ha hf hlength hc G s hs he v 1
  obtain ⟨tc,ec,hC⟩ := hits3_execution20 p code ha hf hlength hc G s hs he v 2
  have argsA := Evals.cons (Eval.var (p:=p) (show env[0]?=some (edgesVal G) from rfl)) (Evals.cons (Eval.var (p:=p) (show env[1]?=some (stateVal s) from rfl)) (Evals.cons (Eval.var (p:=p) (show env[2]?=some (.nat v.val) from rfl)) (Evals.cons (Eval.lit (p:=p) env 0) (Evals.cons (Eval.var (p:=p) (show env[3]?=some (.nat n) from rfl)) (Evals.nil env)))))
  have argsB := Evals.cons (Eval.var (p:=p) (show envA[1]?=some (edgesVal G) from rfl)) (Evals.cons (Eval.var (p:=p) (show envA[2]?=some (stateVal s) from rfl)) (Evals.cons (Eval.var (p:=p) (show envA[3]?=some (.nat v.val) from rfl)) (Evals.cons (Eval.lit (p:=p) envA 1) (Evals.cons (Eval.var (p:=p) (show envA[4]?=some (.nat n) from rfl)) (Evals.nil envA)))))
  have argsC := Evals.cons (Eval.var (p:=p) (show envB[2]?=some (edgesVal G) from rfl)) (Evals.cons (Eval.var (p:=p) (show envB[3]?=some (stateVal s) from rfl)) (Evals.cons (Eval.var (p:=p) (show envB[4]?=some (.nat v.val) from rfl)) (Evals.cons (Eval.lit (p:=p) envB 2) (Evals.cons (Eval.var (p:=p) (show envB[5]?=some (.nat n) from rfl)) (Evals.nil envB)))))
  have callA : BoundedRun p env (.call 9321 [.var 0,.var 1,.var 2,.lit 0,.var 3]) (.nat a)
      (hits3Time20 p n s.length+p.length+30) := by
    refine ⟨_,Eval.call argsA hh ea,?_⟩
    simp only [Nat.size_zero]
    omega
  have callB : BoundedRun p envA (.call 9321 [.var 1,.var 2,.var 3,.lit 1,.var 4]) (.nat b)
      (hits3Time20 p n s.length+p.length+30) := by
    refine ⟨_,Eval.call argsB hh eb,?_⟩
    simp only [Nat.size_one]
    omega
  have callC : BoundedRun p envB (.call 9321 [.var 2,.var 3,.var 4,.lit 2,.var 5]) (.nat c)
      (hits3Time20 p n s.length+p.length+30) := by
    refine ⟨_,Eval.call argsC hh ec,?_⟩
    have size : Nat.size 2≤2 := Nat.size_le.mpr (by decide)
    omega
  have bound (color : Color) : hits3 G s v color≤n := by
    unfold hits3
    exact List.countP_le_length.trans (by simp)
  obtain ⟨td,ed,hD⟩ := best_checks_execution15 p n a b c (bound 0) (bound 1) (bound 2) (edgesVal G) (stateVal s) v.val
  obtain ⟨uA,rA,kA⟩ := callA
  obtain ⟨uB,rB,kB⟩ := callB
  obtain ⟨uC,rC,kC⟩ := callC
  refine ⟨uA+(uB+(uC+td+1)+1)+1,?_,?_⟩
  · have run := Eval.letE rA (Eval.letE rB (Eval.letE rC ed))
    have value : (bestColor3 G s v).val=(if b≤a ∧ c≤a then 0 else if c≤b then 1 else 2) := by
      unfold bestColor3
      dsimp only [a,b,c]
      split_ifs <;> rfl
    simpa only [b3BestBody20,value] using run
  · unfold b3BestTime20
    omega

def b3BestProgram20 : Program := b3CountsProgram20++[(9326,b3BestBody20)]

theorem b3_best_code20 : ServesCode20 b3BestProgram20 := by constructor <;> rfl

theorem b3_best_closed_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) :
    BoundedRun b3BestProgram20 [edgesVal G,stateVal s,.nat v.val,.nat n] b3BestBody20
      (.nat (bestColor3 G s v).val) (b3BestTime20 b3BestProgram20 n s.length) :=
  b3_best_execution20 b3BestProgram20 b3_best_code20 rfl rfl rfl rfl rfl G s hs he v

def b3ChildrenBody20 : Expr :=
  .letE (.call 9326 [.var 0,.var 1,.var 2,.var 3])
    (.letE (.call 39 [.var 1,.var 2,.pair (.var 3) (.var 0),.var 4])
      (.letE (.call 17 [.var 2,.var 3,.pair (.var 4) (.var 1),.var 5])
        (.letE (.call 12 [.var 1,.var 6])
          (.letE (.call 12 [.var 1,.var 7]) keepTwo15))))

def b3ChildrenTime20 (p : Program) (n L : Nat) : Nat :=
  b3BestTime20 p n L+shortChildTime15 p n+longChildTime15 p n+2*rejectionTime15 p n+10*p.length+500

set_option maxHeartbeats 4000000 in
theorem b3_children_execution20 {n : Nat} (p : Program) (code : B2ChildCode15 p) (code20 : ServesCode20 p)
    (hA : lookup p 9318=some hitTargetBody20) (hFilter : lookup p 9319=some hitTargetFilterBody20)
    (hLength : lookup p 287=some lengthBody) (hCount : lookup p 9320=some hitTargetCountBody20)
    (hHits : lookup p 9321=some hits3Body20) (hBest : lookup p 9326=some b3BestBody20)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (v : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat n] b3ChildrenBody20
      (statesVal15 (b3Children g g s v)) (b3ChildrenTime20 p n s.length) := by
  let c := bestColor3 g s v
  let short := (Exec.shortChildC g s v c).1
  let long := (Exec.childC g s v c).1
  let rs := (Exec.rejectC short).1
  let rl := (Exec.rejectC long).1
  let env0 := [edgesVal g,stateVal s,.nat v.val,.nat n]
  let envC := Value.nat c.val::env0
  let envS := stateVal short::envC
  let envL := stateVal long::envS
  let envRS := boolVal rs::envL
  obtain ⟨tc,hc,hC⟩ := b3_best_execution20 p code20 hA hFilter hLength hCount hHits g s hs he v
  have hcCall : Eval p env0 (.call 9326 [.var 0,.var 1,.var 2,.var 3]) (.nat c.val) (15+tc+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil env0))))) hBest hc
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
  have hout : twoValue15 rs rl (stateVal short) (stateVal long)=statesVal15 (b3Children g g s v) := by
    have shortValue : short=shortChild g s v c := Exec.shortChildC_value g s v c
    have longValue : long=child g s v c := Exec.childC_value g s v c
    change twoValue15 rs rl (stateVal short) (stateVal long)=
      statesVal15 ([shortChild g s v c,child g s v c].filter (fun t => !reject t))
    rw [←shortValue,←longValue]
    have rshort : rs=reject short := (Exec.rejectC_spec short).1
    have rlong : rl=reject long := (Exec.rejectC_spec long).1
    cases hRSval : reject short <;> cases hRLval : reject long <;>
      simp [statesVal15,twoValue15,List.filter_cons,rshort,rlong,hRSval,hRLval,listVal]
  rw [hout] at hf
  have hall := Eval.letE hcCall (Eval.letE hsCall (Eval.letE hlCall (Eval.letE hrsCall (Eval.letE hrlCall hf))))
  refine ⟨15+tc+p.length+1+(21+ts+p.length+1+(26+tl+p.length+1+
    (12+trs+p.length+1+(13+trl+p.length+1+tf+1)+1)+1)+1)+1,?_,?_⟩
  · exact hall
  · unfold b3ChildrenTime20
    omega

def b3Program20 : Program := b3BestProgram20++[(9327,b3ChildrenBody20)]

theorem b3_old_code20 : B2ChildCode15 b3Program20 := by constructor <;> rfl

theorem b3_new_code20 : ServesCode20 b3Program20 := by constructor <;> rfl

theorem b3_children_closed_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) :
    BoundedRun b3Program20 [edgesVal G,stateVal s,.nat v.val,.nat n] b3ChildrenBody20
      (statesVal15 (b3Children G G s v)) (b3ChildrenTime20 b3Program20 n s.length) :=
  b3_children_execution20 b3Program20 b3_old_code20 b3_new_code20 rfl rfl rfl rfl rfl rfl G s hs he v

theorem b3_children_time_polynomial20 (p : Program) (n L : Nat) (hL : L≤3*n) :
    b3ChildrenTime20 p n L≤100000000000000000000*(p.length+1)*(n+5)^14 := by
  have hit := hits3_time_polynomial20 p n L hL
  have short := shortChildTime_polynomial15 p n
  have long := longChildTime_polynomial15 p n
  have reject := rejectionTime_polynomial15 p n
  unfold b3ChildrenTime20 b3BestTime20
  calc
    _≤3*(1000000000000000000*(p.length+1)*(n+5)^12)+3*Arithmetic.scalarCeiling (n+3)+3*p.length+200+
      1000000000000*(p.length+1)*(n+5)^11+1000000000000*(p.length+1)*(n+5)^11+
      2*(10000000000*(p.length+1)*(n+5)^11)+10*p.length+500 := by gcongr
    _≤100000000000000000000*(p.length+1)*(n+5)^14 := by
      unfold Arithmetic.scalarCeiling
      generalize p.length=P
      ring_nf
      omega

end SmallDiameterColoring.D3C65.Ordinary20
