import SmallDiameterColoring.ColoringProgram15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation

-- A paid first-order refinement: apply every requested pin sequentially.
-- This preserves the complete source list, not just its solution set.
def pinBody : Expr :=
  .ite (.isnil (.var 1)) (.var 0)
    (.letE (.call 250 [.var 2,.fst (.var 1)])
      (.letE (.call 16 [.pair (.fst (.var 2)) (.var 0),.var 1])
        (.call 255 [.var 0,.snd (.var 3),.var 4])))

theorem pin_cons_exact {n : Nat} (s : Exec.State n) (u : Fin n) (vs : List (Fin n)) (a : Coloring n) :
    Exec.pin s (u::vs) a=Exec.pin (Exec.assigned s u (a u)) vs a := by
  simp only [Exec.pin,Exec.assigned,List.filter_filter]
  apply List.filter_congr
  intro item hi
  by_cases hv : item.1=u <;> simp [hv] <;> tauto

def pinUnit (p : Program) (n depth size : Nat) : Nat :=
  queryFactor p n*(depth+1)+assignedFactor p (n+3)*(size+1)+3*p.length+50

theorem pinUnit_mono_size (p : Program) (n depth a b : Nat) (h : a≤b) :
    pinUnit p n depth a≤pinUnit p n depth b := by
  unfold pinUnit
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _) _

theorem pin_body_execution (p : Program) (hq : lookup p 250=some queryBody)
    (ha : lookup p 16=some assignedBody) (hp : lookup p 255=some pinBody)
    {n : Nat} (s : Exec.State n) (vertices : List (Fin n)) (a : Sampling.ColoringData n) (hg : a.GuessOnly) :
    BoundedRun p [stateVal s,listVal (vertices.map fun v => .nat v.val),guessVal a] pinBody
      (stateVal (Exec.pin s vertices (TwoSAT.eraseColoring a.query)))
      ((vertices.length+1)*pinUnit p n a.depth s.length) := by
  induction vertices generalizing s with
  | nil =>
    have hc : Eval p [stateVal s,listVal ([] : List Value),guessVal a] (.isnil (.var 1)) (.nat 1) 3 :=
      Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call 250 [.var 2,.fst (.var 1)])
      (.letE (.call 16 [.pair (.fst (.var 2)) (.var 0),.var 1])
        (.call 255 [.var 0,.snd (.var 3),.var 4])))
      (by decide : (1:Nat)≠0) hc (Eval.var (p := p) (env := [stateVal s,listVal [],guessVal a]) (i := 0) rfl)
    refine ⟨6,?_,?_⟩
    · simpa [pinBody,Exec.pin,stateVal,listVal,Nat.size_one] using h
    · simp [pinUnit]
  | cons u vs ih =>
    let c := (a.query u).1
    let s' := Exec.assigned s u c
    obtain ⟨ta,haRun,haCost⟩ := assigned_source_execution p ha s u c
    obtain ⟨tr,hrRun,hrCost⟩ := ih s'
    have hl : s'.length≤s.length := Exec.assigned_length s u c
    have hRecCost : tr≤(vs.length+1)*pinUnit p n a.depth s.length :=
      hrCost.trans (Nat.mul_le_mul_left _ (pinUnit_mono_size p n a.depth s'.length s.length hl))
    have hQ := query_body_execution p hq a hg u
    have hQC := queryTime_source_bound p a hg u
    have hQB := Nat.mul_le_mul_left (queryFactor p n) (a.query_bound hg u)
    have hQCost : queryTime p a u≤queryFactor p n*(a.depth+1) := hQC.trans hQB
    let env0 := [stateVal s,listVal ((u::vs).map fun v => .nat v.val),guessVal a]
    let env1 := Value.nat c.val::env0
    let env2 := stateVal s'::env1
    have qargs : Evals p env0 [.var 2,.fst (.var 1)] [guessVal a,.nat u.val] 9 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
    have hQuery := Eval.call qargs hq hQ
    have aargs : Evals p env1 [.pair (.fst (.var 2)) (.var 0),.var 1]
        [pairVal (indexPair (u,c)),stateVal s] 11 :=
      Evals.cons (Eval.pair (Eval.fst (Eval.var rfl)) (Eval.var rfl))
        (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hAssign := Eval.call aargs ha haRun
    have rargs : Evals p env2 [.var 0,.snd (.var 3),.var 4]
        [stateVal s',listVal (vs.map fun v => .nat v.val),guessVal a] 15 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl))
        (Evals.cons (Eval.var rfl) (Evals.nil _)))
    have hRec := Eval.call rargs hp hrRun
    have hTest : Eval p env0 (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    have hall := Eval.ite_zero (yes := .var 0) hTest (Eval.letE hQuery (Eval.letE hAssign hRec))
    refine ⟨3+(9+queryTime p a u+p.length+1+
      (11+ta+p.length+1+(15+tr+p.length+1)+1)+1)+1,?_,?_⟩
    · simpa only [pinBody,pin_cons_exact,c,s',env0,env1,env2,TwoSAT.eraseColoring] using hall
    · simp only [List.length_cons]
      unfold pinUnit at *
      nlinarith

theorem filterMapM_input_cost_lower (f : α → Costed.Run (Option β)) (xs : List α) :
    xs.length+1≤(Costed.filterMapM f xs).2 := by
  induction xs with
  | nil => simp [Costed.filterMapM]
  | cons x xs ih => simp only [Costed.filterMapM,List.length_cons]; omega

theorem pin_source_cost_lower {n : Nat} (s : Exec.State n) (vertices : List (Fin n))
    (a : Sampling.ColoringData n) : s.length+1≤(Sampling.pinC s vertices a.query).2 := by
  exact filterMapM_input_cost_lower _ s

def pinFactor (p : Program) (n depth vertices : Nat) : Nat :=
  (vertices+1)*(queryFactor p n*(depth+1)+assignedFactor p (n+3)+3*p.length+50)

theorem pin_operational_overhead (p : Program) (hq : lookup p 250=some queryBody)
    (ha : lookup p 16=some assignedBody) (hp : lookup p 255=some pinBody)
    {n : Nat} (s : Exec.State n) (vertices : List (Fin n)) (a : Sampling.ColoringData n) (hg : a.GuessOnly) :
    BoundedRun p [stateVal s,listVal (vertices.map fun v => .nat v.val),guessVal a] pinBody
      (stateVal (Sampling.pinC s vertices a.query).1)
      (pinFactor p n a.depth vertices.length*(Sampling.pinC s vertices a.query).2) := by
  obtain ⟨t,ht,hT⟩ := pin_body_execution p hq ha hp s vertices a hg
  refine ⟨t,?_,?_⟩
  · simpa only [Sampling.pinC_value] using ht
  · have hc := pin_source_cost_lower s vertices a
    have h1 : 1≤(Sampling.pinC s vertices a.query).2 := by omega
    unfold pinFactor pinUnit at *
    calc
      t ≤ (vertices.length+1)*(queryFactor p n*(a.depth+1)+assignedFactor p (n+3)*(s.length+1)+3*p.length+50) := hT
      _ ≤ (vertices.length+1)*((queryFactor p n*(a.depth+1)+assignedFactor p (n+3)+3*p.length+50)*
          (Sampling.pinC s vertices a.query).2) := by
        apply Nat.mul_le_mul_left
        have hA := Nat.mul_le_mul_left (assignedFactor p (n+3)) hc
        have hQ := Nat.mul_le_mul_left (queryFactor p n*(a.depth+1)+3*p.length+50) h1
        nlinarith
      _ = _ := by ring

def pinChildBody : Expr :=
  .letE (.call 255 [.var 1,.var 2,.var 3]) (.call 5 [.var 1,.var 0,.var 5])

def pinChildBudget (p : Program) (n vertices depth : Nat) : Nat :=
  (vertices+1)*pinUnit p n depth (3*n)+100000000*(p.length+1)*(n+5)^10+2*p.length+29

theorem pinChild_body_execution (p : Program)
    (h0 : lookup p 0=some memPairBody) (h1 : lookup p 1=some eligibleBody)
    (h2 : lookup p 2=some findBody) (h3 : lookup p 3=some eraseBody)
    (h4 : lookup p 4=some movesBody) (h5 : lookup p 5=some saturateBody)
    (h7 : lookup p 7=some moveTargetsBody) (h8 : lookup p 8=some moveColorsBody)
    (h9 : lookup p 9=some moveOriginsBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (h16 : lookup p 16=some assignedBody) (h250 : lookup p 250=some queryBody)
    (h255 : lookup p 255=some pinBody)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (a : Sampling.ColoringData n) (hg : a.GuessOnly) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [edgesVal g,stateVal s,listVal (vertices.map fun v => .nat v.val),guessVal a,.nat n]
      pinChildBody (stateVal (Sampling.pinChildC g s vertices a.query).1)
      (pinChildBudget p n vertices.length a.depth) := by
  let pinned := Exec.pin s vertices (TwoSAT.eraseColoring a.query)
  have hplen : pinned.length≤3*n := (List.length_filter_le _ _).trans hs
  obtain ⟨tp,hp,hP⟩ := pin_body_execution p h250 h16 h255 s vertices a hg
  obtain ⟨ts,hSat,hS,_,_⟩ := saturate_operational_polynomial p h0 h1 h2 h3 h4 h5 h7 h8 h9 h100 h101 g pinned hplen he
  let env0 := [edgesVal g,stateVal s,listVal (vertices.map fun v => .nat v.val),guessVal a,.nat n]
  let env1 := stateVal pinned::env0
  have argsP : Evals p env0 [.var 1,.var 2,.var 3]
      [stateVal s,listVal (vertices.map fun v => .nat v.val),guessVal a] 13 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have runP := Eval.call argsP h255 hp
  have argsS : Evals p env1 [.var 1,.var 0,.var 5] [edgesVal g,stateVal pinned,.nat n] 13 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have runS := Eval.call argsS h5 hSat
  have hall := Eval.letE runP runS
  refine ⟨13+tp+p.length+1+(13+ts+p.length+1)+1,?_,?_⟩
  · simpa only [pinChildBody,env0,env1,Sampling.pinChildC_value,Exec.pinChild,pinned] using hall
  · have hP' := Nat.mul_le_mul_left (vertices.length+1) (pinUnit_mono_size p n a.depth s.length (3*n) hs)
    unfold pinChildBudget
    omega

end SmallDiameterColoring.SIM14.Family15
