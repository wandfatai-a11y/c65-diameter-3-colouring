import SmallDiameterColoring.CapacityLists15

namespace SmallDiameterColoring.SIM14.Capacity15

open Propagation Arithmetic Family15

def capPairsVal15 {n : Nat} (ps : Capacity.Pairs n) : Value := pairsVal (ps.map indexPair)
def loadFinish15 : Expr := .ite (.bin .eq (.snd (.fst (.var 1))) (.var 2))
  (.bin .add (.var 0) (.lit 1)) (.var 0)
def loadBody15 : Expr := .ite (.isnil (.var 0)) (.lit 0)
  (.letE (.call 306 [.snd (.var 0),.var 1]) loadFinish15)
def loadFactor15 (p : Program) (n : Nat) := p.length+eqBudget (n+3)+scalarCeiling (n+3)+100

theorem load_value_bound15 {n : Nat} (ps : Capacity.Pairs n) (z : Fin n) :
    (Capacity.loadC ps z).1≤ps.length := by
  rw [(Capacity.loadC_spec ps z).1]
  exact List.countP_le_length

set_option maxHeartbeats 3000000 in
theorem load_source_execution15 {n : Nat} (p : Program) (h306 : lookup p 306=some loadBody15)
    (ps : Capacity.Pairs n) (hlen : ps.length≤n) (z : Fin n) :
    BoundedRun p [capPairsVal15 ps,.nat z.val] loadBody15 (.nat (Capacity.loadC ps z).1)
      (loadFactor15 p n*(Capacity.loadC ps z).2) := by
  induction ps with
  | nil =>
    refine ⟨5,?_,?_⟩
    · have hn : Eval p [.nil,.nat z.val] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
      simpa [loadBody15,Capacity.loadC,capPairsVal15,Nat.size_one] using Eval.ite_pos
        (no := .letE (.call 306 [.snd (.var 0),.var 1]) loadFinish15) (by decide) hn (Eval.lit _ 0)
    · simp [loadFactor15,Capacity.loadC]
  | cons item ps ih =>
    obtain ⟨tr,hr,hR⟩ := ih (by have := hlen; simp only [List.length_cons] at this; omega)
    let rest := (Capacity.loadC ps z).1
    let env0 := [capPairsVal15 (item::ps),.nat z.val]
    let envR := Value.nat rest::env0
    have hn : Eval p env0 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have hrCall : Eval p env0 (.call 306 [.snd (.var 0),.var 1]) (.nat rest) (7+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil env0))) h306 hr
    have hc : Eval p envR (.bin .eq (.snd (.fst (.var 1))) (.var 2)) (.nat (evalOp .eq item.2.val z.val))
        (7+scalarCost .eq item.2.val z.val) := Eval.bin .eq (Eval.snd (Eval.fst (Eval.var rfl))) (Eval.var rfl)
    have hEq := eq_scalar_bound item.2.val z.val (n+3) (by have := item.2.isLt; omega) (by have := z.isLt; omega)
    have hrest : rest≤n := (load_value_bound15 ps z).trans (by have := hlen; simp only [List.length_cons] at this; omega)
    have hAdd : scalarCost .add rest 1≤scalarCeiling (n+3) := by
      apply scalarCost_bound <;> (try simp only [evalOp]) <;> omega
    by_cases heq : item.2=z
    · rw [show evalOp .eq item.2.val z.val=1 by simp [evalOp,heq]] at hc
      have hadd : Eval p envR (.bin .add (.var 0) (.lit 1)) (.nat (rest+1)) (3+scalarCost .add rest 1) := by
        simpa only [Nat.size_one] using Eval.bin .add (Eval.var (p := p) (env := envR) (i := 0) rfl) (Eval.lit envR 1)
      have hf := Eval.ite_pos (no := .var 0) (by decide) hc hadd
      have hall := Eval.ite_zero (yes := .lit 0) hn (Eval.letE hrCall hf)
      refine ⟨2+(7+tr+p.length+1+(7+scalarCost .eq item.2.val z.val+(3+scalarCost .add rest 1)+Nat.size 1+1)+1)+1,?_,?_⟩
      · simpa only [loadBody15,loadFinish15,Capacity.loadC,heq,ite_true] using hall
      · simp only [Capacity.loadC,heq,ite_true,Nat.size_one]
        simp only [heq] at hEq
        unfold loadFactor15 at *
        nlinarith
    · have hne : item.2.val≠z.val := by intro h; exact heq (Fin.ext h)
      rw [show evalOp .eq item.2.val z.val=0 by simp [evalOp,hne]] at hc
      have hf := Eval.ite_zero (yes := .bin .add (.var 0) (.lit 1)) hc (Eval.var (p := p) (env := envR) (i := 0) rfl)
      have hall := Eval.ite_zero (yes := .lit 0) hn (Eval.letE hrCall hf)
      refine ⟨2+(7+tr+p.length+1+(7+scalarCost .eq item.2.val z.val+1+1)+1)+1,?_,?_⟩
      · simpa only [loadBody15,loadFinish15,Capacity.loadC,heq,ite_false,Nat.add_zero] using hall
      · simp only [Capacity.loadC,heq,ite_false]
        unfold loadFactor15 at *
        nlinarith

theorem loadFactor_polynomial15 (p : Program) (n : Nat) :
    loadFactor15 p n≤100000*(p.length+1)*(n+5)^4 := by
  unfold loadFactor15 eqBudget scalarCeiling
  ring_nf
  omega

structure IncidenceCode15 (p : Program) : Prop where
  h0 : lookup p 0=some memPairBody
  h14 : lookup p 14=some muScanBody
  h20 : lookup p 20=some ternaryBody15
  h100 : lookup p 100=some appendBody
  h101 : lookup p 101=some rangeBody
  h270 : lookup p 270=some routeBody
  h271 : lookup p 271=some routeScanBody
  h272 : lookup p 272=some incidenceBody

private theorem pickAnd15 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha; obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes := b) ha (Eval.lit env 0),by simp; omega⟩
  | true => exact ⟨_,Eval.ite_pos (no := .lit 0) (by decide) ha hb,by simp; omega⟩

def pickCheck15 : Expr := andExpr (.var 1) (.bin .lt (.var 0) (.var 7))
def pickChoice15 : Expr := .ite pickCheck15 (.pair (.var 2) .nil)
  (.call 307 [.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.snd (.var 10),.var 11])
def pickBody15 : Expr := .ite (.isnil (.var 7)) .nil
  (.letE (.fst (.var 7))
    (.letE (.call 272 [.var 1,.var 2,.var 3,.var 4,.var 6,.var 0,.var 9])
      (.letE (.call 306 [.var 8,.var 1]) pickChoice15)))
def pickStep15 (p : Program) (n d : Nat) :=
  incidenceTime p n+loadFactor15 p n*(n+1)+thresholdTariff15 n d+4*p.length+300

theorem capacity_lt_bound15 (n d l : Nat) (hl : l≤n) :
    scalarCost .lt l d≤thresholdTariff15 n d := by
  have hs : l.size≤l := Nat.size_le.mpr (Nat.lt_two_pow_self (n := l))
  have hr : (evalOp .lt l d).size≤1 := by by_cases h : l<d <;> simp [evalOp,h]
  unfold scalarCost thresholdTariff15
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 3) 1

set_option maxHeartbeats 4000000 in
theorem pick_source_execution15 {n : Nat} (p : Program) (code : IncidenceCode15 p)
    (h306 : lookup p 306=some loadBody15) (h307 : lookup p 307=some pickBody15)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (r w : Fin n) (d : Nat) (u : Fin n) (ps : Capacity.Pairs n) (hps : ps.length≤n)
    (anchors : List (Fin n)) (ha : anchors.length≤n) :
    BoundedRun p [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,.nat u.val,
      capPairsVal15 ps,natsVal (anchors.map Fin.val),.nat n] pickBody15
      (vertexOptionVal15 (Capacity.pickMC (Exec.incidenceC g s r w) d u ps anchors).1)
      (pickStep15 p n d*(anchors.length+1)) := by
  induction anchors with
  | nil =>
    refine ⟨12,?_,?_⟩
    · have hn : Eval p [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,.nat u.val,capPairsVal15 ps,.nil,.nat n]
          (.isnil (.var 7)) (.nat 1) 9 := Eval.isnil_nil (Eval.var rfl)
      simpa [pickBody15,Capacity.pickMC,vertexOptionVal15,natOptionVal15,Nat.size_one] using Eval.ite_pos
        (no := .letE (.fst (.var 7)) (.letE (.call 272 [.var 1,.var 2,.var 3,.var 4,.var 6,.var 0,.var 9])
          (.letE (.call 306 [.var 8,.var 1]) pickChoice15))) (by decide) hn (Eval.nil _)
    · simp [pickStep15]
  | cons z zs ih =>
    obtain ⟨tr,hr,hR⟩ := ih (by have := ha; simp only [List.length_cons] at this; omega)
    obtain ⟨ti,hi,hI⟩ := incidence_body_execution p code.h0 code.h14 code.h20 code.h100 code.h101
      code.h270 code.h271 g s hs he r w u z
    obtain ⟨tl,hl,hL⟩ := load_source_execution15 p h306 ps hps z
    let load := (Capacity.loadC ps z).1
    let env0 := [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,.nat u.val,
      capPairsVal15 ps,natsVal ((z::zs).map Fin.val),.nat n]
    let envZ := Value.nat z.val::env0
    let envI := boolVal (Exec.incidenceC g s r w u z).1::envZ
    let envL := Value.nat load::envI
    have hn : Eval p env0 (.isnil (.var 7)) (.nat 0) 9 := Eval.isnil_pair (Eval.var rfl)
    have hz : Eval p env0 (.fst (.var 7)) (.nat z.val) 9 := Eval.fst (Eval.var rfl)
    have hiCall : Eval p envZ (.call 272 [.var 1,.var 2,.var 3,.var 4,.var 6,.var 0,.var 9])
        (boolVal (Exec.incidenceC g s r w u z).1) (40+ti+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.var rfl) (Evals.nil envZ)))))))) code.h272 hi
    have hlCall : Eval p envI (.call 306 [.var 8,.var 1]) (.nat load) (14+tl+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envI))) h306 hl
    have hLoadPay : tl≤loadFactor15 p n*(n+1) := by
      rw [(Capacity.loadC_spec ps z).2] at hL
      exact hL.trans (Nat.mul_le_mul_left _ (by omega))
    have hcmp : BoundedRun p envL (.bin .lt (.var 0) (.var 7)) (boolVal (decide (load<d)))
        (thresholdTariff15 n d+9) := by
      refine ⟨9+scalarCost .lt load d,?_,?_⟩
      · simpa [evalOp,boolVal] using Eval.bin .lt (Eval.var (p := p) (env := envL) (i := 0) rfl) (Eval.var (i := 7) rfl)
      · have hh := capacity_lt_bound15 n d load ((load_value_bound15 ps z).trans hps)
        omega
    have hEdge : BoundedRun p envL (.var 1) (boolVal (Exec.incidenceC g s r w u z).1) 2 := ⟨_,Eval.var rfl,le_rfl⟩
    obtain ⟨tf,hf,hF⟩ := pickAnd15 hEdge hcmp
    cases hb : ((Exec.incidenceC g s r w u z).1 && decide (load<d)) with
    | true =>
      rw [hb] at hf
      have hsome : Eval p envL (.pair (.var 2) .nil) (.pair (.nat z.val) .nil) 5 := Eval.pair (Eval.var rfl) (Eval.nil _)
      have hchoice := Eval.ite_pos (no := .call 307 [.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.snd (.var 10),.var 11])
        (by decide) hf hsome
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hz (Eval.letE hiCall (Eval.letE hlCall hchoice)))
      refine ⟨9+(9+(40+ti+p.length+1+(14+tl+p.length+1+(tf+5+Nat.size 1+1)+1)+1)+1)+1,?_,?_⟩
      · simpa [pickBody15,pickChoice15,pickCheck15,Capacity.pickMC,hb,load,vertexOptionVal15,natOptionVal15] using hall
      · have hm : pickStep15 p n d≤pickStep15 p n d*((z::zs).length+1) := Nat.le_mul_of_pos_right _ (by simp)
        simp only [Nat.size_one]
        unfold pickStep15 at hm ⊢
        omega
    | false =>
      rw [hb] at hf
      have hrCall : Eval p envL (.call 307 [.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.snd (.var 10),.var 11])
          (vertexOptionVal15 (Capacity.pickMC (Exec.incidenceC g s r w) d u ps zs).1) (83+tr+p.length+1) :=
        Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
            (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl))
              (Evals.cons (Eval.var rfl) (Evals.nil envL)))))))))) h307 hr
      have hchoice := Eval.ite_zero (yes := .pair (.var 2) .nil) hf hrCall
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hz (Eval.letE hiCall (Eval.letE hlCall hchoice)))
      refine ⟨9+(9+(40+ti+p.length+1+(14+tl+p.length+1+(tf+(83+tr+p.length+1)+1)+1)+1)+1)+1,?_,?_⟩
      · simpa [pickBody15,pickChoice15,pickCheck15,Capacity.pickMC,hb,load] using hall
      · simp only [List.length_cons] at *
        unfold pickStep15 at *
        nlinarith

def greedyChoice15 : Expr := .ite (.isnil (.var 0)) (.var 1)
  (.pair (.pair (.fst (.var 8)) (.fst (.var 0))) (.var 1))
def greedyBody15 : Expr := .ite (.isnil (.var 6)) .nil
  (.letE (.call 308 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.snd (.var 6),.var 7])
    (.letE (.call 307 [.var 1,.var 2,.var 3,.var 4,.var 5,.fst (.var 7),.var 0,.var 6,.var 8]) greedyChoice15))
def greedyStep15 (p : Program) (n d : Nat) := pickStep15 p n d*(n+1)+2*p.length+200

set_option maxHeartbeats 4000000 in
theorem greedy_source_execution15 {n : Nat} (p : Program) (code : IncidenceCode15 p)
    (h306 : lookup p 306=some loadBody15) (h307 : lookup p 307=some pickBody15)
    (h308 : lookup p 308=some greedyBody15)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (r w : Fin n) (d : Nat) (anchors origins : List (Fin n)) (ha : anchors.length≤n) (ho : origins.length≤n) :
    BoundedRun p [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,
      natsVal (anchors.map Fin.val),natsVal (origins.map Fin.val),.nat n] greedyBody15
      (capPairsVal15 (Capacity.greedyMC (Exec.incidenceC g s r w) anchors d origins).1)
      (greedyStep15 p n d*(origins.length+1)) := by
  induction origins with
  | nil =>
    have hn : Eval p [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,natsVal (anchors.map Fin.val),.nil,.nat n]
        (.isnil (.var 6)) (.nat 1) 8 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨11,?_,?_⟩
    · simpa [greedyBody15,Capacity.greedyMC,capPairsVal15,Nat.size_one] using Eval.ite_pos
        (no := .letE (.call 308 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.snd (.var 6),.var 7])
          (.letE (.call 307 [.var 1,.var 2,.var 3,.var 4,.var 5,.fst (.var 7),.var 0,.var 6,.var 8]) greedyChoice15))
        (by decide) hn (Eval.nil _)
    · simp [greedyStep15]
  | cons u us ih =>
    have htail : us.length≤n := by have := ho; simp only [List.length_cons] at this; omega
    obtain ⟨tr,hr,hR⟩ := ih htail
    let tail := (Capacity.greedyMC (Exec.incidenceC g s r w) anchors d us).1
    have htailLen : tail.length≤n := by
      dsimp only [tail]
      rw [Capacity.greedyMC_value]
      exact (Capacity.greedy_length _ _ _ _).trans htail
    obtain ⟨tp,hp,hP⟩ := pick_source_execution15 p code h306 h307 g s hs he r w d u tail htailLen anchors ha
    have hPpay : tp≤pickStep15 p n d*(n+1) := hP.trans (Nat.mul_le_mul_left _ (by omega))
    let chosen := (Capacity.pickMC (Exec.incidenceC g s r w) d u tail anchors).1
    let env0 := [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,natsVal (anchors.map Fin.val),natsVal ((u::us).map Fin.val),.nat n]
    let envP := capPairsVal15 tail::env0
    let envQ := vertexOptionVal15 chosen::envP
    have hn : Eval p env0 (.isnil (.var 6)) (.nat 0) 8 := Eval.isnil_pair (Eval.var rfl)
    have hrCall : Eval p env0 (.call 308 [.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.snd (.var 6),.var 7])
        (capPairsVal15 tail) (46+tr+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
          (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil env0))))))))) h308 hr
    have hpCall : Eval p envP (.call 307 [.var 1,.var 2,.var 3,.var 4,.var 5,.fst (.var 7),.var 0,.var 6,.var 8])
        (vertexOptionVal15 chosen) (56+tp+p.length+1) :=
      Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl))
          (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
            (Evals.cons (Eval.var rfl) (Evals.nil envP)))))))))) h307 hp
    cases hchosen : chosen with
    | none =>
      have hnil : Eval p envQ (.isnil (.var 0)) (.nat 1) 2 := by
        simp only [envQ,hchosen,vertexOptionVal15,natOptionVal15,Option.map_none]
        exact Eval.isnil_nil (Eval.var rfl)
      have hcase := Eval.ite_pos (no := .pair (.pair (.fst (.var 8)) (.fst (.var 0))) (.var 1))
        (by decide) hnil (Eval.var (p := p) (env := envQ) (i := 1) rfl)
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hrCall (Eval.letE hpCall hcase))
      refine ⟨8+(46+tr+p.length+1+(56+tp+p.length+1+(2+2+Nat.size 1+1)+1)+1)+1,?_,?_⟩
      · have hsource : (Capacity.greedyMC (Exec.incidenceC g s r w) anchors d (u::us)).1=tail := by
          simp only [Capacity.greedyMC]
          rw [show (Capacity.pickMC (Exec.incidenceC g s r w) d u
            (Capacity.greedyMC (Exec.incidenceC g s r w) anchors d us).1 anchors).1=none from hchosen]
        rw [hsource]
        exact hall
      · simp only [List.length_cons,Nat.size_one] at *
        unfold greedyStep15 at *
        nlinarith
    | some z =>
      have hnil : Eval p envQ (.isnil (.var 0)) (.nat 0) 2 := by
        simp only [envQ,hchosen,vertexOptionVal15,natOptionVal15,Option.map_some]
        exact Eval.isnil_pair (Eval.var rfl)
      have hz : Eval p envQ (.fst (.var 0)) (.nat z.val) 2 := by
        simp only [envQ,hchosen,vertexOptionVal15,natOptionVal15,Option.map_some]
        exact Eval.fst (Eval.var rfl)
      have hcons : Eval p envQ (.pair (.pair (.fst (.var 8)) (.fst (.var 0))) (.var 1))
          (capPairsVal15 ((u,z)::tail)) 16 :=
        Eval.pair (Eval.pair (Eval.fst (Eval.var rfl)) hz) (Eval.var rfl)
      have hcase := Eval.ite_zero (yes := .var 1) hnil hcons
      have hall := Eval.ite_zero (yes := .nil) hn (Eval.letE hrCall (Eval.letE hpCall hcase))
      refine ⟨8+(46+tr+p.length+1+(56+tp+p.length+1+(2+16+1)+1)+1)+1,?_,?_⟩
      · have hsource : (Capacity.greedyMC (Exec.incidenceC g s r w) anchors d (u::us)).1=(u,z)::tail := by
          simp only [Capacity.greedyMC]
          rw [show (Capacity.pickMC (Exec.incidenceC g s r w) d u
            (Capacity.greedyMC (Exec.incidenceC g s r w) anchors d us).1 anchors).1=some z from hchosen]
        rw [hsource]
        exact hall
      · simp only [List.length_cons] at *
        unfold greedyStep15 at *
        nlinarith

set_option maxHeartbeats 6000000 in
theorem greedyStep_polynomial15 (p : Program) (n d : Nat) :
    greedyStep15 p n d≤1000000000000*(p.length+1)*(n+5)^12*(d.size+5)^4 := by
  have hi := incidenceTime_polynomial p n
  have hl := loadFactor_polynomial15 p n
  have hm : greedyStep15 p n d≤
      (10000000000*(p.length+1)*(n+5)^9+100000*(p.length+1)*(n+5)^4*(n+1)+
        thresholdTariff15 n d+4*p.length+300)*(n+1)+2*p.length+200 := by
    unfold greedyStep15 pickStep15
    gcongr
  apply hm.trans
  unfold thresholdTariff15
  ring_nf
  omega

end SmallDiameterColoring.SIM14.Capacity15
