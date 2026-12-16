import SmallDiameterColoring.C65OrdinaryCanonicalRuntime19

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec SIM14 SIM14.Propagation SIM14.Family15
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

-- The guess is finite const/update data. Its query is not a unit-cost oracle.
def pinChild19 {n : Nat} (G : EGraph n) (s : State n) (vertices : List (Fin n))
    (a : Sampling.ColoringData n) : Costed.Run (State n) :=
  let pinned := (Sampling.pinC s vertices a.query).1
  let result := saturateC G pinned
  (result.1,(vertices.length+1)*pinUnit D2Program15.d2Program15 n a.depth s.length+
    saturateFactor D2Program15.d2Program15 n*result.2+2*D2Program15.d2Program15.length+29)

theorem pin_child_value19 {n : Nat} (G : EGraph n) (s : State n) (vertices : List (Fin n))
    (a : Sampling.ColoringData n) :
    (pinChild19 G s vertices a).1=pinChild G s vertices (TwoSAT.eraseColoring a.query) := by
  simp only [pinChild19,Sampling.pinC_value,saturateC_result,pinChild]

theorem pin_child_eval19 {n : Nat} (G : EGraph n) (s : State n) (vertices : List (Fin n))
    (a : Sampling.ColoringData n) (guess : a.GuessOnly) :
    BoundedRun D2Program15.d2Program15
      [edgesVal G,stateVal s,listVal (vertices.map fun v => .nat v.val),guessVal a,.nat n]
      pinChildBody (stateVal (pinChild19 G s vertices a).1) (pinChild19 G s vertices a).2 := by
  let p := D2Program15.d2Program15
  let pinned := pin s vertices (TwoSAT.eraseColoring a.query)
  obtain ⟨tp,hp,hP⟩ := pin_body_execution p rfl rfl rfl s vertices a guess
  obtain ⟨ts,hs,hS⟩ := saturate_source_execution p rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl G pinned
  let env := [edgesVal G,stateVal s,listVal (vertices.map fun v => .nat v.val),guessVal a,.nat n]
  let env1 := stateVal pinned::env
  have callPin : Eval p env (.call 255 [.var 1,.var 2,.var 3]) (stateVal pinned) (13+tp+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env)))) rfl hp
  have callSat : Eval p env1 (.call 5 [.var 1,.var 0,.var 5]) (stateVal (saturateC G pinned).1) (13+ts+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1)))) rfl hs
  refine ⟨13+tp+p.length+1+(13+ts+p.length+1)+1,?_,?_⟩
  · simpa only [pinChildBody,pinChild19,Sampling.pinC_value,pinned] using Eval.letE callPin callSat
  · simp only [pinChild19,Sampling.pinC_value]
    change 13+tp+p.length+1+(13+ts+p.length+1)+1≤
      (vertices.length+1)*pinUnit p n a.depth s.length+saturateFactor p n*(saturateC G pinned).2+2*p.length+29
    omega

def pinChildConstant19 : Nat := 10000000000*(D2Program15.d2Program15.length+1)

theorem pin_child_count19 {n N : Nat} (G : EGraph n) (s : State n) (vertices : List (Fin n))
    (a : Sampling.ColoringData n) (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N)
    (hv : vertices.length≤N) (hd : a.depth≤N) :
    (pinChild19 G s vertices a).2≤pinChildConstant19*(N+5)^10 := by
  let p := D2Program15.d2Program15
  let pinned := (Sampling.pinC s vertices a.query).1
  have hl : pinned.length≤s.length := by
    dsimp only [pinned]
    rw [Sampling.pinC_value]
    exact List.length_filter_le _ _
  have prop := propagate_count19 G pinned hn (hl.trans hs) he
  have factor := (saturateFactor_polynomial p n).trans
    (Nat.mul_le_mul_left (100000*(p.length+1)) (Nat.pow_le_pow_left (by omega : n+5≤N+5) 5))
  have pinBound : (vertices.length+1)*pinUnit p n a.depth s.length≤1000000*(p.length+1)*(N+5)^6 := by
    calc
      _≤(N+1)*pinUnit p N N (3*N) := by
        unfold pinUnit queryFactor assignedFactor Arithmetic.scalarCeiling eqBudget
        gcongr
      _≤1000000*(p.length+1)*(N+5)^6 := by
        unfold pinUnit queryFactor assignedFactor Arithmetic.scalarCeiling eqBudget
        generalize p.length=P
        ring_nf
        omega
  have satBound : saturateFactor p n*(saturateC G pinned).2≤100000000*(p.length+1)*(N+5)^10 := by
    have h := Nat.mul_le_mul factor prop
    calc
      _≤(100000*(p.length+1)*(N+5)^5)*(1000*(N+5)^5) := h
      _=100000000*(p.length+1)*(N+5)^10 := by ring
  have power : (N+5)^6≤(N+5)^10 := Nat.pow_le_pow_right (by omega) (by omega)
  have pinLarge := pinBound.trans (Nat.mul_le_mul_left (1000000*(p.length+1)) power)
  have one : 1≤(N+5)^10 := by
    have h : 0<(N+5)^10 := by positivity
    omega
  change (vertices.length+1)*pinUnit p n a.depth s.length+saturateFactor p n*(saturateC G pinned).2+2*p.length+29≤10000000000*(p.length+1)*(N+5)^10
  nlinarith

theorem generated_pin_child_eval19 {n N : Nat} (G : EGraph n) (s : State n) (vertices : List (Fin n))
    (a : Sampling.ColoringData n) (member : a∈(Sampling.coloringsDataC vertices).1)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) (hv : vertices.length≤N) :
    ∃ticks, Eval D2Program15.d2Program15
      [edgesVal G,stateVal s,listVal (vertices.map fun v => .nat v.val),guessVal a,.nat n]
      pinChildBody (stateVal (pinChild G s vertices (TwoSAT.eraseColoring a.query))) ticks ∧
      ticks≤pinChildConstant19*(N+5)^10 := by
  obtain ⟨guess,depth⟩ := Sampling.coloringsDataC_depth vertices a member
  obtain ⟨t,ht,hT⟩ := pin_child_eval19 G s vertices a guess
  refine ⟨t,?_,hT.trans (pin_child_count19 G s vertices a hn hs he hv (depth.trans_le hv))⟩
  simpa only [pin_child_value19] using ht

def guessBudget19 (N : Nat) : Nat := pinChildConstant19*(N+5)^10

theorem pin_child_bound19 {n N : Nat} (G : EGraph n) (s : State n) (vertices : List (Fin n))
    (a : Sampling.ColoringData n) (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N)
    (hv : vertices.length≤N) (hd : a.depth≤N) :
    (pinChild19 G s vertices a).2≤guessBudget19 N :=
  pin_child_count19 G s vertices a hn hs he hv hd

-- The entire finite family is generated by existing first-order list code.
theorem generated_guesses_eval19 {n : Nat} (vertices : List (Fin n)) :
    Eval D2Program15.d2Program15 [listVal (vertices.map fun v => .nat v.val)] coloringsBody
      (guessesVal (Sampling.coloringsDataC vertices).1)
      (coloringsTime D2Program15.d2Program15 vertices.length) :=
  colorings_body_execution D2Program15.d2Program15 rfl rfl rfl rfl vertices

theorem generated_guesses_cost19 {n : Nat} (vertices : List (Fin n)) :
    coloringsTime D2Program15.d2Program15 vertices.length≤
      (vertices.length+1)*3^vertices.length*(10*D2Program15.d2Program15.length+200) :=
  coloringsTime_bound _ _

end SmallDiameterColoring.D3C65.Ordinary19
