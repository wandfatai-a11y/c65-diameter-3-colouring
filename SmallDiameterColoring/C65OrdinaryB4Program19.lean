import SmallDiameterColoring.C65OrdinaryTwoPin19
import SmallDiameterColoring.C65OrdinaryCanonical19

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec D3 SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

-- Five input cells: edges, domains, first vertex, second vertex, order.
def twoPinLiteralBody19 (c d : Color) : Expr :=
  .letE (.call 16 [.pair (.var 2) (.lit c.val),.var 1])
    (.call 17 [.var 1,.var 0,.pair (.var 4) (.lit d.val),.var 5])

theorem twoPin_literal_eval19 {n N : Nat} (G : EGraph n) (s : State n) (v z : Fin n) (c d : Color)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    ∃ticks, Eval rulesProgram15 [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n]
      (twoPinLiteralBody19 c d) (stateVal (twoChild G s v z c d)) ticks ∧
      ticks≤twoPinMachineConstant19*(N+5)^10 := by
  let p := rulesProgram15
  obtain ⟨ta,ha,hA⟩ := assigned_source_execution p rfl s v c
  obtain ⟨tc,hc,hC⟩ := child_source_execution p rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl G (assigned s v c) z d
  have factor := (childFactor_polynomial p n).trans
    (Nat.mul_le_mul_left (1000000*(p.length+1)) (Nat.pow_le_pow_left (by omega : n+5≤N+5) 5))
  have firstFactor : assignedFactor p (n+3)≤childFactor p n := by unfold childFactor; omega
  have padding : 3*N+1≤(N+5)^5 := by ring_nf; omega
  have firstBound : ta≤1000000*(p.length+1)*(N+5)^10 := by
    have h := hA.trans (Nat.mul_le_mul (firstFactor.trans factor) (by omega : s.length+1≤(N+5)^5))
    calc
      ta≤(1000000*(p.length+1)*(N+5)^5)*(N+5)^5 := h
      _=1000000*(p.length+1)*(N+5)^10 := by ring
  have assignedLength := assigned_length s v c
  have sourceCost := child_count_base19 G (assigned s v c) z d hn (assignedLength.trans hs) he
  have poly := source_propagation_polynomial N
  have small : 18*N+2≤1000*(N+5)^5 := by ring_nf; omega
  have childCost : (childC G (assigned s v c) z d).2≤2000*(N+5)^5 := by nlinarith
  have secondBound : tc≤2000000000*(p.length+1)*(N+5)^10 := by
    have h := hC.trans (Nat.mul_le_mul factor childCost)
    calc
      tc≤(1000000*(p.length+1)*(N+5)^5)*(2000*(N+5)^5) := h
      _=2000000000*(p.length+1)*(N+5)^10 := by ring
  let env0 := [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n]
  let env1 := stateVal (assigned s v c)::env0
  have firstCall : Eval p env0 (.call 16 [.pair (.var 2) (.lit c.val),.var 1]) (stateVal (assigned s v c)) (c.val.size+10+ta+p.length+1) :=
    by
      have hp : Eval p env0 (.pair (.var 2) (.lit c.val)) (pairVal (indexPair (v,c))) (3+(c.val.size+1)+1) := Eval.pair (Eval.var rfl) (Eval.lit _ _)
      have raw := Eval.call (Evals.cons hp (Evals.cons (Eval.var (show env0[1]?=some (stateVal s) from rfl)) (Evals.nil env0))) (show lookup p 16=some assignedBody from rfl) ha
      convert raw using 1 <;> omega
  have secondCall : Eval p env1 (.call 17 [.var 1,.var 0,.pair (.var 4) (.lit d.val),.var 5])
      (stateVal (childC G (assigned s v c) z d).1) (d.val.size+21+tc+p.length+1) :=
    by
      have hp : Eval p env1 (.pair (.var 4) (.lit d.val)) (pairVal (indexPair (z,d))) (5+(d.val.size+1)+1) := Eval.pair (Eval.var rfl) (Eval.lit _ _)
      have raw := Eval.call (Evals.cons (Eval.var (show env1[1]?=some (edgesVal G) from rfl)) (Evals.cons (Eval.var (show env1[0]?=some (stateVal (assigned s v c)) from rfl)) (Evals.cons hp (Evals.cons (Eval.var (show env1[5]?=some (.nat n) from rfl)) (Evals.nil env1))))) (show lookup p 17=some childBody from rfl) hc
      convert raw using 1 <;> omega
  refine ⟨(c.val.size+10+ta+p.length+1)+(d.val.size+21+tc+p.length+1)+1,?_,?_⟩
  · simpa only [twoPinLiteralBody19,childC_value,child,twoChild] using Eval.letE firstCall secondCall
  · have hcsize : c.val.size≤2 := by apply Nat.size_le.mpr; have := c.isLt; norm_num; omega
    have hdsize : d.val.size≤2 := by apply Nat.size_le.mpr; have := d.isLt; norm_num; omega
    have scale : 1≤(N+5)^10 := by
      have positive : 0<(N+5)^10 := by positivity
      omega
    change (c.val.size+10+ta+p.length+1)+(d.val.size+21+tc+p.length+1)+1≤1000000000000*(p.length+30)*(N+5)^10
    nlinarith

-- Every trial performs its own propagation and rejection, including discarded trials.
def b4TrialStates19 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n) (c d : Color) : List (State n) :=
  [twoChild G s v z c d].filter (fun t => !reject t)

def b4TrialBody19 (c d : Color) : Expr :=
  .letE (twoPinLiteralBody19 c d)
    (.letE (.call 12 [.var 0,.var 5])
      (.ite (.var 0) .nil (.pair (.var 1) .nil)))

def b4TrialConstant19 : Nat := twoPinMachineConstant19+10000000000*(rulesProgram15.length+1)+rulesProgram15.length+100

theorem b4_trial_eval19 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n) (c d : Color)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    ∃ticks, Eval rulesProgram15 [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n]
      (b4TrialBody19 c d) (statesVal15 (b4TrialStates19 G s v z c d)) ticks ∧
      ticks≤b4TrialConstant19*(n+5)^11 := by
  let p := rulesProgram15
  let t := twoChild G s v z c d
  let env := [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n]
  obtain ⟨tp,hp,hP⟩ := twoPin_literal_eval19 G s v z c d (le_refl n) hs he
  have htlen : t.length≤3*n := (Solver18.two_child_length18 G s v z c d).trans hs
  obtain ⟨tr,hr,hR⟩ := rejection_execution_bound15 p rules_code15 t htlen
  have rej : Eval p (stateVal t::env) (.call 12 [.var 0,.var 5]) (boolVal (reject t)) (10+tr+p.length+1) := by
    have raw := Eval.call (Evals.cons (Eval.var (show (stateVal t::env)[0]?=some (stateVal t) from rfl))
      (Evals.cons (Eval.var (show (stateVal t::env)[5]?=some (.nat n) from rfl)) (Evals.nil (stateVal t::env))))
      (show lookup p 12=some rejectBody from rfl) hr
    simpa only [(rejectC_spec _).1] using raw
  let env2 := boolVal (reject t)::stateVal t::env
  have branch : ∃tb, Eval p env2 (.ite (.var 0) .nil (.pair (.var 1) .nil))
      (statesVal15 (b4TrialStates19 G s v z c d)) tb ∧ tb≤6 := by
    cases hrej : reject t with
    | false =>
      refine ⟨6,?_,by omega⟩
      have h : Eval p env2 (.ite (.var 0) .nil (.pair (.var 1) .nil)) (.pair (stateVal t) .nil) 6 := Eval.ite_zero (Eval.var (show env2[0]?=some (.nat 0) by simp [env2,boolVal,hrej]))
        (Eval.pair (Eval.var (show env2[1]?=some (stateVal t) from rfl)) (Eval.nil env2))
      simpa only [statesVal15,b4TrialStates19,show twoChild G s v z c d=t from rfl,hrej,Bool.not_false,List.filter_cons,List.filter_nil,Bool.true_eq,List.map_cons,List.map_nil,listVal] using h
    | true =>
      refine ⟨4,?_,by omega⟩
      have h : Eval p env2 (.ite (.var 0) .nil (.pair (.var 1) .nil)) .nil (1+1+(1:Nat).size+1) := Eval.ite_pos (by decide : (1:Nat)≠0)
        (Eval.var (show env2[0]?=some (.nat 1) by simp [env2,boolVal,hrej])) (Eval.nil env2)
      simpa only [statesVal15,b4TrialStates19,show twoChild G s v z c d=t from rfl,hrej,Nat.size_one,Bool.not_true,List.filter_cons,List.filter_nil,Bool.false_eq,List.map_nil,listVal] using h
  obtain ⟨tb,hb,hB⟩ := branch
  refine ⟨tp+(10+tr+p.length+1)+tb+2,?_,?_⟩
  · simpa only [b4TrialBody19,Nat.add_assoc] using Eval.letE hp (Eval.letE rej hb)
  · have hrr := hR.trans (rejectionTime_polynomial15 p n)
    have hpow : (n+5)^10≤(n+5)^11 := Nat.pow_le_pow_right (by omega) (by omega)
    have hp' := hP.trans (Nat.mul_le_mul_left twoPinMachineConstant19 hpow)
    have one : 1≤(n+5)^11 := by
      have h : 0<(n+5)^11 := by positivity
      omega
    change tp+(10+tr+p.length+1)+tb+2≤(twoPinMachineConstant19+10000000000*(p.length+1)+p.length+100)*(n+5)^11
    nlinarith

def b4TrialsBody19 : List (Color×Color) → Expr
  | [] => .nil
  | h::hs => .call 100 [b4TrialBody19 h.1 h.2,b4TrialsBody19 hs]

def b4TrialsStates19 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n) (ps : List (Color×Color)) : List (State n) :=
  ps.flatMap (fun p => b4TrialStates19 G s v z p.1 p.2)

theorem b4_trials_eval19 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (ps : List (Color×Color)) :
    ∃ticks, Eval rulesProgram15 [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n]
      (b4TrialsBody19 ps) (statesVal15 (b4TrialsStates19 G s v z ps)) ticks ∧
      ticks≤ps.length*(b4TrialConstant19*(n+5)^11+2*rulesProgram15.length+24)+1 := by
  let p := rulesProgram15
  let env := [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n]
  induction ps with
  | nil => exact ⟨1,Eval.nil env,by simp⟩
  | cons a rest ih =>
    obtain ⟨ta,ha,hA⟩ := b4_trial_eval19 G s v z a.1 a.2 hs he
    obtain ⟨tb,hb,hB⟩ := ih
    let front := b4TrialStates19 G s v z a.1 a.2
    let back := b4TrialsStates19 G s v z rest
    have happ := Arithmetic.append_body_execution p rfl (front.map stateVal) (back.map stateVal)
    have raw := Eval.call (Evals.cons ha (Evals.cons hb (Evals.nil env))) (show lookup p 100=some Arithmetic.appendBody from rfl) happ
    have len : front.length≤1 := List.length_filter_le _ _
    have fee : Arithmetic.appendTime p (front.map stateVal).length≤p.length+20 := by
      simp only [List.length_map,Arithmetic.appendTime]
      nlinarith
    refine ⟨ta+(tb+1+1)+1+Arithmetic.appendTime p (front.map stateVal).length+p.length+1,?_,?_⟩
    · simpa only [b4TrialsBody19,b4TrialsStates19,List.flatMap_cons,statesVal15,List.map_append] using raw
    · simp only [List.length_cons]
      nlinarith

def b4InequalityBody19 : Expr := b4TrialsBody19 distinctColorPairs

theorem b4_inequality_eval19 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    ∃ticks, Eval rulesProgram15 [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n]
      b4InequalityBody19 (statesVal15 (Preliminary18.straightChildren18 G s (.b4 v z))) ticks ∧
      ticks≤6*(b4TrialConstant19*(n+5)^11+2*rulesProgram15.length+24)+1 := by
  have value (ps : List (Color×Color)) : b4TrialsStates19 G s v z ps =
      (ps.map (fun a => twoChild G s v z a.1 a.2)).filter (fun t => !reject t) := by
    induction ps with
    | nil => rfl
    | cons a ps ih => simp only [b4TrialsStates19,List.flatMap_cons,b4TrialStates19,List.map_cons,List.filter_cons] at *; split <;> simp_all
  obtain ⟨t,ht,hT⟩ := b4_trials_eval19 G s v z hs he distinctColorPairs
  refine ⟨t,?_,?_⟩
  · simpa only [b4InequalityBody19,value,Preliminary18.straightChildren18] using ht
  · simpa only [distinctColorPairs_length] using hT

def b4InequalityConstant19 : Nat := 6*b4TrialConstant19+12*rulesProgram15.length+145

theorem b4_inequality_polynomial_eval19 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    ∃ticks, Eval rulesProgram15 [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n]
      b4InequalityBody19 (statesVal15 (Preliminary18.straightChildren18 G s (.b4 v z))) ticks ∧
      ticks≤b4InequalityConstant19*(n+5)^11 := by
  obtain ⟨t,ht,hT⟩ := b4_inequality_eval19 G s v z hs he
  refine ⟨t,ht,?_⟩
  have h : 1≤(n+5)^11 := by
    have positive : 0<(n+5)^11 := by positivity
    omega
  unfold b4InequalityConstant19
  nlinarith

theorem reachable_b4_inequality_eval19 {initial : Solver18.Problem18}
    (hp : Solver18.Admissible18 initial) (canonical : Canonical19 initial)
    {fuel : Nat} {p : Solver18.Problem18} (reach : Solver18.Reachable18 initial fuel p)
    (v z : Fin p.vertices) :
    ∃ticks, Eval rulesProgram15 [edgesVal p.graph,stateVal p.state,.nat v.val,.nat z.val,.nat p.vertices]
      b4InequalityBody19 (statesVal15 (Preliminary18.straightChildren18 p.graph p.state (.b4 v z))) ticks ∧
      ticks≤b4InequalityConstant19*(initial.vertices+5)^11 := by
  have hc := reachable_canonical19 hp canonical reach
  obtain ⟨t,ht,hT⟩ := b4_inequality_polynomial_eval19 p.graph p.state v z hc.1 hc.2
  refine ⟨t,ht,hT.trans ?_⟩
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have hn := (Solver18.reachable_invariants18 hp reach).2.2
  omega

end SmallDiameterColoring.D3C65.Ordinary19
