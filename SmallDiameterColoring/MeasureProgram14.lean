import SmallDiameterColoring.NormalizationProgram14

namespace SmallDiameterColoring.SIM14.Propagation

private theorem measureAnd {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha
  obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false =>
    refine ⟨ta+(Nat.size 0+1)+1,Eval.ite_zero (yes := b) ha (Eval.lit env 0),?_⟩
    norm_num
    omega
  | true =>
    refine ⟨ta+tb+Nat.size 1+1,Eval.ite_pos (no := .lit 0) (by decide) ha hb,?_⟩
    norm_num
    omega

def muChecks : Expr := andExpr (.var 3) (andExpr (.var 2) (.var 1))
def muFinish : Expr := .ite muChecks (.bin .add (.var 0) (.lit 1)) (.var 0)
def muQueries : Expr :=
  .letE (.call 0 [.pair (.var 0) (.lit 0),.var 1])
    (.letE (.call 0 [.pair (.var 1) (.lit 1),.var 2])
      (.letE (.call 0 [.pair (.var 2) (.lit 2),.var 3])
        (.letE (.call 14 [.var 4,.snd (.var 5)]) muFinish)))
def muScanBody : Expr := .ite (.isnil (.var 1)) (.lit 0) (.letE (.fst (.var 1)) muQueries)
def muBody : Expr := .letE (.call 101 [.var 1]) (.call 14 [.var 1,.var 0])
def muScanStep (p : Program) (n : Nat) : Nat :=
  3*memFactor p (n+3)*(3*n+1)+10*p.length+Arithmetic.scalarCeiling n+200
def muTime (p : Program) (n : Nat) : Nat :=
  Arithmetic.rangeTime p n+muScanStep p n*(n+1)+2*p.length+13

private theorem measure_checks (p : Program) (rest : Nat) (u : Nat) (state vertices : Value)
    (a b c : Bool) :
    BoundedRun p [.nat rest,boolVal c,boolVal b,boolVal a,.nat u,state,vertices] muChecks
      (boolVal (a&&b&&c)) 15 := by
  let env := [.nat rest,boolVal c,boolVal b,boolVal a,.nat u,state,vertices]
  have ha : BoundedRun p env (.var 3) (boolVal a) 4 := ⟨_,Eval.var rfl,le_rfl⟩
  have hb : BoundedRun p env (.var 2) (boolVal b) 3 := ⟨_,Eval.var rfl,le_rfl⟩
  have hc : BoundedRun p env (.var 1) (boolVal c) 2 := ⟨_,Eval.var rfl,le_rfl⟩
  obtain ⟨t,ht,hT⟩ := measureAnd ha (measureAnd hb hc)
  refine ⟨t,?_,hT⟩
  simpa only [muChecks,Bool.and_assoc] using ht

set_option maxHeartbeats 2000000 in
theorem muScan_body_execution {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (s : Exec.State n) (hs : s.length≤3*n)
    (vs : List (Fin n)) (hlen : vs.length≤n) :
    BoundedRun p [stateVal s,natsVal (vs.map Fin.val)] muScanBody
      (.nat (vs.countP (fun v => (Exec.ternaryC s v).1))) (muScanStep p n*(vs.length+1)) := by
  have hState : ∀x∈s.map indexPair,x.1≤n+3 ∧ x.2≤n+3 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    simp only [indexPair]
    omega
  induction vs with
  | nil =>
    have hn : Eval p [stateVal s,natsVal []] (.isnil (.var 1)) (.nat 1) 3 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨6,?_,?_⟩
    · simpa [muScanBody,Nat.size_one] using Eval.ite_pos
        (no := .letE (.fst (.var 1)) muQueries) (by decide) hn (Eval.lit _ 0)
    · simp [muScanStep]
  | cons v vs ih =>
    obtain ⟨tr,hr,hR⟩ := ih (by simpa using (show vs.length≤n by have := hlen; simp only [List.length_cons] at this; omega))
    let rest := vs.countP (fun v => (Exec.ternaryC s v).1)
    let vertices := natsVal ((v::vs).map Fin.val)
    let env0 := [stateVal s,vertices]
    let envV := Value.nat v.val::env0
    let a := Exec.memC (v,(0 : Color)) s
    let b := Exec.memC (v,(1 : Color)) s
    let c := Exec.memC (v,(2 : Color)) s
    let envA := boolVal a.1::envV
    let envB := boolVal b.1::envA
    let envC := boolVal c.1::envB
    let envR := Value.nat rest::envC
    have hv : v.val≤n+3 := by have := v.isLt; omega
    obtain ⟨ta,ha,hA⟩ := stateQuery_execution p h0 (s.map indexPair) v.val 0 (n+3) hv (by omega)
      hState envV 0 1 rfl rfl
    obtain ⟨tb,hb,hB⟩ := stateQuery_execution p h0 (s.map indexPair) v.val 1 (n+3) hv (by omega)
      hState envA 1 2 rfl rfl
    obtain ⟨tc,hc,hC⟩ := stateQuery_execution p h0 (s.map indexPair) v.val 2 (n+3) hv (by omega)
      hState envB 2 3 rfl rfl
    have hm0 := memC_indexPair (v,(0 : Color)) s
    have hm1 := memC_indexPair (v,(1 : Color)) s
    have hm2 := memC_indexPair (v,(2 : Color)) s
    simp only [indexPair] at hm0 hm1 hm2
    norm_num at hm0 hm1 hm2
    rw [hm0] at ha hA
    rw [hm1] at hb hB
    rw [hm2] at hc hC
    have hrCall : Eval p envC (.call 14 [.var 4,.snd (.var 5)]) (.nat rest) (15+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil envC))) h14 hr
    have hrest : rest≤n := by
      have hc := List.countP_le_length (p := fun v => (Exec.ternaryC s v).1) (l := vs)
      dsimp only [rest]
      have hlen' : vs.length≤n := by simp only [List.length_cons] at hlen; omega
      exact hc.trans hlen'
    have hadd : scalarCost .add rest 1≤Arithmetic.scalarCeiling n :=
      Arithmetic.scalarCost_bound .add rest 1 (n+2) (by omega) (by omega) (by simp [evalOp]; omega)
    obtain ⟨tcheck,hcheck,hCheck⟩ := measure_checks p rest v.val (stateVal s) vertices a.1 b.1 c.1
    have hTernary : (Exec.ternaryC s v).1=(a.1&&b.1&&c.1) := rfl
    have hAmax : ta≤memFactor p (n+3)*(3*n+1)+p.length+9 := by
      have hmem : a.2≤3*n+1 := (Exec.memC_bound (v,(0 : Color)) s).trans (by omega)
      simp only [Nat.size_zero] at hA
      dsimp only [a] at hmem
      nlinarith
    have hBmax : tb≤memFactor p (n+3)*(3*n+1)+p.length+12 := by
      have hmem : b.2≤3*n+1 := (Exec.memC_bound (v,(1 : Color)) s).trans (by omega)
      simp only [Nat.size_one] at hB
      dsimp only [b] at hmem
      nlinarith
    have hCmax : tc≤memFactor p (n+3)*(3*n+1)+p.length+15 := by
      have hmem : c.2≤3*n+1 := (Exec.memC_bound (v,(2 : Color)) s).trans (by omega)
      have htwo : Nat.size 2=2 := by change Nat.size (Nat.bit false 1)=2; rw [Nat.size_bit (by decide),Nat.size_one]
      simp only [htwo] at hC
      dsimp only [c] at hmem
      nlinarith
    have hu : Eval p env0 (.fst (.var 1)) (.nat v.val) 3 := Eval.fst (Eval.var rfl)
    have hn : Eval p env0 (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    cases ht : (Exec.ternaryC s v).1 with
    | false =>
      rw [←hTernary,ht] at hcheck
      simp only [boolVal,Bool.false_eq_true,ite_false] at hcheck
      have hfinish := Eval.ite_zero (yes := .bin .add (.var 0) (.lit 1)) hcheck
        (Eval.var (env := envR) (i := 0) rfl)
      have hall := Eval.ite_zero (yes := .lit 0) hn
        (Eval.letE hu (Eval.letE ha (Eval.letE hb (Eval.letE hc (Eval.letE hrCall hfinish)))))
      refine ⟨3+(3+(ta+(tb+(tc+(15+tr+p.length+1+(tcheck+1+1)+1)+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [muScanBody,muQueries,muFinish,List.countP_cons,ht,Bool.false_eq_true,ite_false,Nat.add_zero] using hall
      · simp only [List.length_cons]
        unfold muScanStep at *
        nlinarith
    | true =>
      rw [←hTernary,ht] at hcheck
      simp only [boolVal,ite_true] at hcheck
      have hAdd : Eval p envR (.bin .add (.var 0) (.lit 1)) (.nat (rest+1)) (1+(Nat.size 1+1)+scalarCost .add rest 1) :=
        Eval.bin .add (Eval.var rfl) (Eval.lit envR 1)
      have hfinish := Eval.ite_pos (no := .var 0) (by decide) hcheck hAdd
      have hall := Eval.ite_zero (yes := .lit 0) hn
        (Eval.letE hu (Eval.letE ha (Eval.letE hb (Eval.letE hc (Eval.letE hrCall hfinish)))))
      refine ⟨3+(3+(ta+(tb+(tc+(15+tr+p.length+1+
        (tcheck+(1+(Nat.size 1+1)+scalarCost .add rest 1)+Nat.size 1+1)+1)+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [muScanBody,muQueries,muFinish,List.countP_cons,ht,ite_true] using hall
      · simp only [List.length_cons,Nat.size_one]
        unfold muScanStep at *
        nlinarith

theorem mu_source_execution {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (s : Exec.State n) (hs : s.length≤3*n) :
    BoundedRun p [stateVal s,.nat n] muBody (.nat (Exec.muC s).1) (muTime p n) := by
  let env0 := [stateVal s,.nat n]
  let env1 := natsVal (List.range n)::env0
  have hrange := Arithmetic.range_body_execution p h100 h101 n
  have hrCall : Eval p env0 (.call 101 [.var 1]) (natsVal (List.range n)) (4+Arithmetic.rangeTime p n+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.nil env0)) h101 hrange
  obtain ⟨ts,hsEval,hS⟩ := muScan_body_execution p h0 h14 s hs (List.finRange n) (by simp)
  rw [List.map_coe_finRange] at hsEval
  have hCount : (List.finRange n).countP (fun v => (Exec.ternaryC s v).1)=(Exec.muC s).1 := by
    rw [(Exec.muC_spec s).1]
    unfold Exec.mu
    simp only [Exec.ternaryC_result]
  rw [hCount] at hsEval
  have hsCall : Eval p env1 (.call 14 [.var 1,.var 0]) (.nat (Exec.muC s).1) (6+ts+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1))) h14 hsEval
  have hall := Eval.letE hrCall hsCall
  refine ⟨4+Arithmetic.rangeTime p n+p.length+1+(6+ts+p.length+1)+1,?_,?_⟩
  · simpa only [muBody] using hall
  · simp only [List.length_finRange] at hS
    unfold muTime
    omega

theorem muTime_polynomial (p : Program) (n : Nat) :
    muTime p n≤1000000*(p.length+1)*(n+5)^5 := by
  have hr := Arithmetic.rangeTime_bound p n
  unfold muTime muScanStep memFactor eqBudget
  unfold Arithmetic.scalarCeiling at hr ⊢
  ring_nf at hr ⊢
  omega

theorem mu_source_counter_overhead {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (s : Exec.State n) (hs : s.length≤3*n) :
    BoundedRun p [stateVal s,.nat n] muBody (.nat (Exec.muC s).1)
      (1000000*(p.length+1)*(n+5)^5*(Exec.muC s).2) := by
  obtain ⟨t,ht,hT⟩ := mu_source_execution p h0 h14 h100 h101 s hs
  have hpos : 1≤(Exec.muC s).2 := by simp only [Exec.muC]; omega
  refine ⟨t,ht,?_⟩
  have hmul := Nat.mul_le_mul_left (1000000*(p.length+1)*(n+5)^5) hpos
  exact (hT.trans (muTime_polynomial p n)).trans (by simpa only [Nat.mul_one] using hmul)

end SmallDiameterColoring.SIM14.Propagation
