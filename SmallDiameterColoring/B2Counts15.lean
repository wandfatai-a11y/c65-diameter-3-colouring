import SmallDiameterColoring.B2Discovery15

namespace SmallDiameterColoring.SIM14.Propagation

def destCountFinish15 : Expr := .ite (.var 1) (.bin .add (.var 0) (.lit 1)) (.var 0)
def destCountScanBody15 : Expr := .ite (.isnil (.var 3)) (.lit 0)
  (.letE (.fst (.var 3))
    (.letE (.call 29 [.var 1,.var 2,.var 3,.var 0,.var 5])
      (.letE (.call 31 [.var 2,.var 3,.var 4,.snd (.var 5),.var 6]) destCountFinish15)))
def destCountBody15 : Expr := .letE (.call 101 [.var 3])
  (.call 31 [.var 1,.var 2,.var 3,.var 0,.var 4])
def destCountStep15 (p : Program) (n : Nat) := witnessTime15 p n+Arithmetic.scalarCeiling (n+3)+3*p.length+200
def destCountTime15 (p : Program) (n : Nat) :=
  Arithmetic.rangeTime p n+destCountStep15 p n*(n+1)+2*p.length+50

set_option maxHeartbeats 3000000 in
theorem destCountScan_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (h27 : lookup p 27=some pathFindBody15) (h28 : lookup p 28=some pathSearchBody15)
    (h29 : lookup p 29=some destBody15) (h31 : lookup p 31=some destCountScanBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (v : Fin n) (us : List (Fin n)) (hlen : us.length≤n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,natsVal (us.map Fin.val),.nat n] destCountScanBody15
      (.nat (us.countP (fun u => (Exec.destC g s v u).1))) (destCountStep15 p n*(us.length+1)) := by
  induction us with
  | nil =>
    refine ⟨8,?_,?_⟩
    · simpa [destCountScanBody15,Nat.size_one] using Eval.ite_pos
        (no := .letE (.fst (.var 3)) (.letE (.call 29 [.var 1,.var 2,.var 3,.var 0,.var 5])
          (.letE (.call 31 [.var 2,.var 3,.var 4,.snd (.var 5),.var 6]) destCountFinish15)))
        (by decide) (Eval.isnil_nil (Eval.var (p := p)
          (env := [edgesVal g,stateVal s,.nat v.val,.nil,.nat n]) (i := 3) rfl)) (Eval.lit _ 0)
    · simp [destCountStep15]
  | cons u us ih =>
    obtain ⟨tr,hr,hR⟩ := ih (by have := hlen; simp only [List.length_cons] at this; omega)
    obtain ⟨td,hd,hD⟩ := dest_source_execution15 p h0 h14 h20 h25 h26 h27 h28 h100 h101 g s hs he v u
    let rest := us.countP (fun u => (Exec.destC g s v u).1)
    let env0 := [edgesVal g,stateVal s,.nat v.val,natsVal ((u::us).map Fin.val),.nat n]
    let envU := Value.nat u.val::env0
    let envD := boolVal (Exec.destC g s v u).1::envU
    let envR := Value.nat rest::envD
    have hn : Eval p env0 (.isnil (.var 3)) (.nat 0) 5 := Eval.isnil_pair (Eval.var rfl)
    have hu : Eval p env0 (.fst (.var 3)) (.nat u.val) 5 := Eval.fst (Eval.var rfl)
    have hdCall : Eval p envU (.call 29 [.var 1,.var 2,.var 3,.var 0,.var 5])
        (boolVal (Exec.destC g s v u).1) (22+td+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envU)))))) h29 hd
    have hrCall : Eval p envD (.call 31 [.var 2,.var 3,.var 4,.snd (.var 5),.var 6]) (.nat rest)
        (32+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil envD)))))) h31 hr
    have hrest : rest≤n := (show rest≤us.length from List.countP_le_length).trans
      (by have := hlen; simp only [List.length_cons] at this; omega)
    have hAddBound : scalarCost .add rest 1≤Arithmetic.scalarCeiling (n+3) := by
      apply Arithmetic.scalarCost_bound <;> (try simp only [evalOp]) <;> omega
    cases hb : (Exec.destC g s v u).1 with
    | false =>
      have hc : Eval p envR (.var 1) (.nat 0) 2 := by simp only [envR,envD,hb,boolVal]; exact Eval.var rfl
      have hf := Eval.ite_zero (yes := .bin .add (.var 0) (.lit 1)) hc (Eval.var (p := p) (env := envR) (i := 0) rfl)
      have hall := Eval.ite_zero (yes := .lit 0) hn (Eval.letE hu (Eval.letE hdCall (Eval.letE hrCall hf)))
      refine ⟨5+(5+(22+td+p.length+1+(32+tr+p.length+1+(2+1+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [destCountScanBody15,destCountFinish15,List.countP_cons,hb,ite_false] using hall
      · simp only [List.length_cons] at *
        unfold destCountStep15 at *
        nlinarith
    | true =>
      have hc : Eval p envR (.var 1) (.nat 1) 2 := by simp only [envR,envD,hb,boolVal]; exact Eval.var rfl
      have hadd : Eval p envR (.bin .add (.var 0) (.lit 1)) (.nat (rest+1))
          (3+scalarCost .add rest 1) := by
        simpa only [Nat.size_one] using Eval.bin .add (Eval.var (p := p) (env := envR) (i := 0) rfl) (Eval.lit envR 1)
      have hf := Eval.ite_pos (no := .var 0) (by decide) hc hadd
      have hall := Eval.ite_zero (yes := .lit 0) hn (Eval.letE hu (Eval.letE hdCall (Eval.letE hrCall hf)))
      refine ⟨5+(5+(22+td+p.length+1+(32+tr+p.length+1+
        (2+(3+scalarCost .add rest 1)+Nat.size 1+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [destCountScanBody15,destCountFinish15,List.countP_cons,hb,ite_true] using hall
      · simp only [List.length_cons,Nat.size_one] at *
        unfold destCountStep15 at *
        nlinarith

theorem destCount_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (h27 : lookup p 27=some pathFindBody15) (h28 : lookup p 28=some pathSearchBody15)
    (h29 : lookup p 29=some destBody15) (h31 : lookup p 31=some destCountScanBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (v : Fin n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat n] destCountBody15
      (.nat (Exec.destCountC g s v).1) (destCountTime15 p n) := by
  obtain ⟨t,ht,hT⟩ := destCountScan_execution15 p h0 h14 h20 h25 h26 h27 h28 h29 h31 h100 h101
    g s hs he v (List.finRange n) (by simp)
  rw [List.map_coe_finRange] at ht
  have ho : (List.finRange n).countP (fun u => (Exec.destC g s v u).1)=(Exec.destCountC g s v).1 := by
    simp only [Exec.destCountC,Exec.countPC_value,(Exec.ofFnC_spec _).1]
    rfl
  rw [ho] at ht
  let env0 := [edgesVal g,stateVal s,.nat v.val,.nat n]
  let envR := natsVal (List.range n)::env0
  have hrange := Arithmetic.range_body_execution p h100 h101 n
  have hr : Eval p env0 (.call 101 [.var 3]) (natsVal (List.range n)) (6+Arithmetic.rangeTime p n+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.nil env0)) h101 hrange
  have hc : Eval p envR (.call 31 [.var 1,.var 2,.var 3,.var 0,.var 4]) (.nat (Exec.destCountC g s v).1)
      (21+t+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envR)))))) h31 ht
  refine ⟨_,Eval.letE hr hc,?_⟩
  simp only [List.length_finRange] at hT
  unfold destCountTime15
  omega

theorem destCount_value_le15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (v : Fin n) :
    (Exec.destCountC g s v).1≤n := by
  simp only [Exec.destCountC,Exec.countPC_value,(Exec.ofFnC_spec _).1]
  exact List.countP_le_length.trans (by simp)

theorem destCountTime_polynomial15 (p : Program) (n : Nat) :
    destCountTime15 p n≤1000000000*(p.length+1)*(n+5)^10 := by
  have hr := Arithmetic.rangeTime_bound p n
  have hw := witnessTime_polynomial15 p n
  have hm : destCountTime15 p n≤Arithmetic.rangeTime p n+
      (10000000*(p.length+1)*(n+5)^8+Arithmetic.scalarCeiling (n+3)+3*p.length+200)*(n+1)+2*p.length+50 := by
    unfold destCountTime15 destCountStep15
    gcongr
  apply hm.trans
  unfold Arithmetic.scalarCeiling at hr ⊢
  ring_nf at hr ⊢
  omega

def hitFlag15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (v : Fin n) (c : Color) (u : Fin n) : Bool :=
  (Exec.destC g s v u).1 && (Exec.memC ((Exec.witnessC g s v u).1,c) s).1

def hitsFinish15 : Expr := .ite (andExpr (.var 3) (.var 1)) (.bin .add (.var 0) (.lit 1)) (.var 0)
def hitsScanBody15 : Expr := .ite (.isnil (.var 4)) (.lit 0)
  (.letE (.fst (.var 4))
    (.letE (.call 29 [.var 1,.var 2,.var 3,.var 0,.var 6])
      (.letE (.call 30 [.var 2,.var 3,.var 4,.var 1,.var 7])
        (.letE (.call 0 [.pair (.var 0) (.var 6),.var 4])
          (.letE (.call 33 [.var 4,.var 5,.var 6,.var 7,.snd (.var 8),.var 9]) hitsFinish15)))))
def hitsBody15 : Expr := .letE (.call 101 [.var 4])
  (.call 33 [.var 1,.var 2,.var 3,.var 4,.var 0,.var 5])
def hitsStep15 (p : Program) (n : Nat) := 2*witnessTime15 p n+memFactor p (n+3)*(3*n+1)+
  Arithmetic.scalarCeiling (n+3)+10*p.length+300
def hitsTime15 (p : Program) (n : Nat) :=
  Arithmetic.rangeTime p n+hitsStep15 p n*(n+1)+2*p.length+50

theorem atom_pair_query15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (s : Exec.State n) (hs : s.length≤3*n) (u : Fin n) (c : Color)
    (env : List Value) (i j k : Nat) (hu : env[i]?=some (.nat u.val))
    (hc : env[j]?=some (.nat c.val)) (hst : env[k]?=some (stateVal s)) :
    BoundedRun p env (.call 0 [.pair (.var i) (.var j),.var k]) (boolVal (Exec.memC (u,c) s).1)
      (memFactor p (n+3)*(3*n+1)+p.length+i+j+k+10) := by
  have hxs : ∀x∈s.map indexPair,x.1≤n+3 ∧ x.2≤n+3 := by
    intro x hx; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h1 := a.1.isLt; have h2 := a.2.isLt
    simp only [indexPair]; omega
  obtain ⟨t,ht,hT⟩ := memPair_body_execution p h0 (indexPair (u,c)) (s.map indexPair) (n+3)
    (by have h1 := u.isLt; have h2 := c.isLt; simp only [indexPair]; omega) hxs
  rw [memC_indexPair] at ht hT
  have hm := Exec.memC_bound (u,c) s
  have hb : t≤memFactor p (n+3)*(3*n+1) :=
    hT.trans (Nat.mul_le_mul_left _ (hm.trans (by omega)))
  refine ⟨_,Eval.call (Evals.cons (Eval.pair (Eval.var hu) (Eval.var hc))
    (Evals.cons (Eval.var hst) (Evals.nil env))) h0 ht,?_⟩
  omega

private theorem hitsAnd15 {p : Program} {env : List Value} {x y : Bool}
    (hx : env[3]?=some (boolVal x)) (hy : env[1]?=some (boolVal y)) :
    BoundedRun p env (andExpr (.var 3) (.var 1)) (boolVal (x&&y)) 9 := by
  have ha := Eval.var (p := p) hx
  have hb := Eval.var (p := p) hy
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes := .var 1) ha (Eval.lit env 0),by norm_num⟩
  | true => exact ⟨_,Eval.ite_pos (no := .lit 0) (by decide) ha hb,by norm_num⟩

set_option maxHeartbeats 4000000 in
theorem hitsScan_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (h27 : lookup p 27=some pathFindBody15) (h28 : lookup p 28=some pathSearchBody15)
    (h29 : lookup p 29=some destBody15) (h30 : lookup p 30=some witnessBody15)
    (h33 : lookup p 33=some hitsScanBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (v : Fin n) (c : Color) (us : List (Fin n)) (hlen : us.length≤n) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat c.val,natsVal (us.map Fin.val),.nat n] hitsScanBody15
      (.nat (us.countP (hitFlag15 g s v c))) (hitsStep15 p n*(us.length+1)) := by
  induction us with
  | nil =>
    refine ⟨9,?_,?_⟩
    · have hn : Eval p [edgesVal g,stateVal s,.nat v.val,.nat c.val,.nil,.nat n]
          (.isnil (.var 4)) (.nat 1) 6 := Eval.isnil_nil (Eval.var rfl)
      simpa only [hitsScanBody15,List.countP_nil,Nat.size_one,Nat.size_zero] using Eval.ite_pos
        (no := .letE (.fst (.var 4))
          (.letE (.call 29 [.var 1,.var 2,.var 3,.var 0,.var 6])
            (.letE (.call 30 [.var 2,.var 3,.var 4,.var 1,.var 7])
              (.letE (.call 0 [.pair (.var 0) (.var 6),.var 4])
                (.letE (.call 33 [.var 4,.var 5,.var 6,.var 7,.snd (.var 8),.var 9]) hitsFinish15)))))
        (by decide) hn (Eval.lit _ 0)
    · simp [hitsStep15]
  | cons u us ih =>
    obtain ⟨tr,hr,hR⟩ := ih (by have := hlen; simp only [List.length_cons] at this; omega)
    obtain ⟨td,hd,hD⟩ := dest_source_execution15 p h0 h14 h20 h25 h26 h27 h28 h100 h101 g s hs he v u
    obtain ⟨tw,hw,hW⟩ := witness_source_execution15 p h0 h14 h20 h25 h26 h27 h28 h100 h101 g s hs he v u
    let rest := us.countP (hitFlag15 g s v c)
    let w := (Exec.witnessC g s v u).1
    let env0 := [edgesVal g,stateVal s,.nat v.val,.nat c.val,natsVal ((u::us).map Fin.val),.nat n]
    let envU := Value.nat u.val::env0
    let envD := boolVal (Exec.destC g s v u).1::envU
    let envW := Value.nat w.val::envD
    let envM := boolVal (Exec.memC (w,c) s).1::envW
    let envR := Value.nat rest::envM
    have hn : Eval p env0 (.isnil (.var 4)) (.nat 0) 6 := Eval.isnil_pair (Eval.var rfl)
    have hu : Eval p env0 (.fst (.var 4)) (.nat u.val) 6 := Eval.fst (Eval.var rfl)
    have hdCall : Eval p envU (.call 29 [.var 1,.var 2,.var 3,.var 0,.var 6])
        (boolVal (Exec.destC g s v u).1) (23+td+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envU)))))) h29 hd
    have hwCall : Eval p envD (.call 30 [.var 2,.var 3,.var 4,.var 1,.var 7]) (.nat w.val)
        (28+tw+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envD)))))) h30 hw
    obtain ⟨tm,hm,hM⟩ := atom_pair_query15 p h0 s hs w c envW 0 6 4 rfl rfl rfl
    have hrCall : Eval p envM (.call 33 [.var 4,.var 5,.var 6,.var 7,.snd (.var 8),.var 9]) (.nat rest)
        (53+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl))
          (Evals.cons (Eval.var rfl) (Evals.nil envM))))))) h33 hr
    obtain ⟨tc,hc,hC⟩ := hitsAnd15 (p := p) (env := envR) rfl rfl
    have hrest : rest≤n := (show rest≤us.length from List.countP_le_length).trans
      (by have := hlen; simp only [List.length_cons] at this; omega)
    have hAddBound : scalarCost .add rest 1≤Arithmetic.scalarCeiling (n+3) := by
      apply Arithmetic.scalarCost_bound <;> (try simp only [evalOp]) <;> omega
    cases hb : hitFlag15 g s v c u with
    | false =>
      change Eval p envR (andExpr (.var 3) (.var 1)) (boolVal (hitFlag15 g s v c u)) tc at hc
      rw [hb] at hc
      have hf := Eval.ite_zero (yes := .bin .add (.var 0) (.lit 1)) hc (Eval.var (p := p) (env := envR) (i := 0) rfl)
      have hall := Eval.ite_zero (yes := .lit 0) hn
        (Eval.letE hu (Eval.letE hdCall (Eval.letE hwCall (Eval.letE hm (Eval.letE hrCall hf)))))
      refine ⟨6+(6+(23+td+p.length+1+(28+tw+p.length+1+(tm+(53+tr+p.length+1+
        (tc+1+1)+1)+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [hitsScanBody15,hitsFinish15,List.countP_cons,hb,ite_false] using hall
      · simp only [List.length_cons] at *
        unfold hitsStep15 at *
        nlinarith
    | true =>
      change Eval p envR (andExpr (.var 3) (.var 1)) (boolVal (hitFlag15 g s v c u)) tc at hc
      rw [hb] at hc
      have hadd : Eval p envR (.bin .add (.var 0) (.lit 1)) (.nat (rest+1)) (3+scalarCost .add rest 1) := by
        simpa only [Nat.size_one] using Eval.bin .add (Eval.var (p := p) (env := envR) (i := 0) rfl) (Eval.lit envR 1)
      have hf := Eval.ite_pos (no := .var 0) (by decide) hc hadd
      have hall := Eval.ite_zero (yes := .lit 0) hn
        (Eval.letE hu (Eval.letE hdCall (Eval.letE hwCall (Eval.letE hm (Eval.letE hrCall hf)))))
      refine ⟨6+(6+(23+td+p.length+1+(28+tw+p.length+1+(tm+(53+tr+p.length+1+
        (tc+(3+scalarCost .add rest 1)+Nat.size 1+1)+1)+1)+1)+1)+1)+1,?_,?_⟩
      · simpa only [hitsScanBody15,hitsFinish15,List.countP_cons,hb,ite_true] using hall
      · simp only [List.length_cons,Nat.size_one] at *
        unfold hitsStep15 at *
        nlinarith

theorem hits_source_execution15 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (h14 : lookup p 14=some muScanBody) (h20 : lookup p 20=some ternaryBody15)
    (h25 : lookup p 25=some binaryBody15) (h26 : lookup p 26=some pathBody15)
    (h27 : lookup p 27=some pathFindBody15) (h28 : lookup p 28=some pathSearchBody15)
    (h29 : lookup p 29=some destBody15) (h30 : lookup p 30=some witnessBody15)
    (h33 : lookup p 33=some hitsScanBody15)
    (h100 : lookup p 100=some Arithmetic.appendBody) (h101 : lookup p 101=some Arithmetic.rangeBody)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) (v : Fin n) (c : Color) :
    BoundedRun p [edgesVal g,stateVal s,.nat v.val,.nat c.val,.nat n] hitsBody15
      (.nat (Exec.hitsC g s v c).1) (hitsTime15 p n) := by
  obtain ⟨t,ht,hT⟩ := hitsScan_execution15 p h0 h14 h20 h25 h26 h27 h28 h29 h30 h33 h100 h101
    g s hs he v c (List.finRange n) (by simp)
  rw [List.map_coe_finRange] at ht
  have ho : (List.finRange n).countP (hitFlag15 g s v c)=(Exec.hitsC g s v c).1 := by
    simp only [Exec.hitsC,Exec.countPC_value,(Exec.ofFnC_spec _).1,hitFlag15]
    rfl
  rw [ho] at ht
  let env0 := [edgesVal g,stateVal s,.nat v.val,.nat c.val,.nat n]
  let envR := natsVal (List.range n)::env0
  have hrange := Arithmetic.range_body_execution p h100 h101 n
  have hr : Eval p env0 (.call 101 [.var 4]) (natsVal (List.range n)) (7+Arithmetic.rangeTime p n+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.nil env0)) h101 hrange
  have hc : Eval p envR (.call 33 [.var 1,.var 2,.var 3,.var 4,.var 0,.var 5]) (.nat (Exec.hitsC g s v c).1)
      (28+t+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envR))))))) h33 ht
  refine ⟨_,Eval.letE hr hc,?_⟩
  simp only [List.length_finRange] at hT
  unfold hitsTime15
  omega

theorem hits_value_le15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (v : Fin n) (c : Color) :
    (Exec.hitsC g s v c).1≤n := by
  simp only [Exec.hitsC,Exec.countPC_value,(Exec.ofFnC_spec _).1]
  exact List.countP_le_length.trans (by simp)

theorem hitsTime_polynomial15 (p : Program) (n : Nat) :
    hitsTime15 p n≤1000000000*(p.length+1)*(n+5)^10 := by
  have hr := Arithmetic.rangeTime_bound p n
  have hw := witnessTime_polynomial15 p n
  have hm : hitsTime15 p n≤Arithmetic.rangeTime p n+
      (2*(10000000*(p.length+1)*(n+5)^8)+memFactor p (n+3)*(3*n+1)+
        Arithmetic.scalarCeiling (n+3)+10*p.length+300)*(n+1)+2*p.length+50 := by
    unfold hitsTime15 hitsStep15
    gcongr
  apply hm.trans
  unfold Arithmetic.scalarCeiling at hr
  unfold Arithmetic.scalarCeiling memFactor eqBudget
  ring_nf at hr ⊢
  omega

end SmallDiameterColoring.SIM14.Propagation
