import SmallDiameterColoring.CapacityAssignment15

namespace SmallDiameterColoring.SIM14.Capacity15

open Propagation Arithmetic Family15

def reversalFlag15 {n : Nat} (ps : Capacity.Pairs n) (d : Nat) (z : Fin n) : Costed.Run Bool :=
  let load := Capacity.loadC ps z
  (decide (load.1=d),load.2+1)
def reversalFlagBody15 : Expr := .letE (.call 306 [.fst (.var 1),.var 0])
  (.bin .eq (.var 0) (.snd (.var 2)))
def reversalFilterBody15 : Expr := filterLoopBody 311 310
def reversalBody15 : Expr :=
  .letE (.call 305 [.var 0,.var 1,.var 2,.var 5])
    (.letE (.call 309 [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6])
      (.letE (.pair (.var 0) (.var 6))
        (.letE (.call 311 [.var 2,.var 0]) (.pair (.var 7) (.var 0)))))
def reversalFlagFactor15 (p : Program) (n d : Nat) := loadFactor15 p n+thresholdTariff15 n d+p.length+100
def reversalFactor15 (p : Program) (n d : Nat) :=
  anchorFactor15 p n+assignmentFactor15 p n d+loopFactor p (reversalFlagFactor15 p n d)+10*p.length+200

structure ReversalCode15 (p : Program) : Prop extends AssignmentCode15 p where
  h309 : lookup p 309=some assignmentBody15
  h310 : lookup p 310=some reversalFlagBody15
  h311 : lookup p 311=some reversalFilterBody15

theorem capacity_eq_bound15 (n d l : Nat) (hl : l≤n) :
    scalarCost .eq l d≤thresholdTariff15 n d := by
  have hs : l.size≤l := Nat.size_le.mpr (Nat.lt_two_pow_self (n := l))
  have hr : (evalOp .eq l d).size≤1 := by by_cases h : l=d <;> simp [evalOp,h]
  unfold scalarCost thresholdTariff15
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 3) 1

theorem reversal_flag_execution15 {n : Nat} (p : Program) (h306 : lookup p 306=some loadBody15)
    (ps : Capacity.Pairs n) (hlen : ps.length≤n) (d : Nat) (z : Fin n) :
    BoundedRun p [.nat z.val,.pair (capPairsVal15 ps) (.nat d)] reversalFlagBody15
      (boolVal (reversalFlag15 ps d z).1) (reversalFlagFactor15 p n d*(reversalFlag15 ps d z).2) := by
  let env0 := [Value.nat z.val,.pair (capPairsVal15 ps) (.nat d)]
  let count := (Capacity.loadC ps z).1
  let envL := Value.nat count::env0
  obtain ⟨tl,hl,hL⟩ := load_source_execution15 p h306 ps hlen z
  have hlCall : Eval p env0 (.call 306 [.fst (.var 1),.var 0]) (.nat count) (7+tl+p.length+1) :=
    Eval.call (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil env0))) h306 hl
  have hc : Eval p envL (.bin .eq (.var 0) (.snd (.var 2))) (boolVal (decide (count=d)))
      (5+scalarCost .eq count d) := by
    simpa [evalOp,boolVal] using Eval.bin .eq (Eval.var (p := p) (env := envL) (i := 0) rfl) (Eval.snd (Eval.var (i := 2) rfl))
  have hC := capacity_eq_bound15 n d count ((load_value_bound15 ps z).trans hlen)
  have hp : 1≤(reversalFlag15 ps d z).2 := by simp only [reversalFlag15]; omega
  have hload : (Capacity.loadC ps z).2≤(reversalFlag15 ps d z).2 := by simp only [reversalFlag15]; omega
  have hLpay := hL.trans (Nat.mul_le_mul_left (loadFactor15 p n) hload)
  have hsmall := Nat.mul_le_mul_left (thresholdTariff15 n d+p.length+100) hp
  refine ⟨_,Eval.letE hlCall hc,?_⟩
  unfold reversalFlagFactor15
  nlinarith

set_option maxHeartbeats 4000000 in
theorem reversal_source_execution15 {n : Nat} (p : Program) (code : ReversalCode15 p)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (r w : Fin n) (d : Nat) :
    BoundedRun p [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,.nat n] reversalBody15
      (natsVal ((Sampling.reversalSeedsC g s r w d).1.map Fin.val))
      (reversalFactor15 p n d*(Sampling.reversalSeedsC g s r w d).2) := by
  let anchors := (Exec.anchorListC g s r).1
  let assigned := (Exec.capacityAssignmentC g s r w d).1
  let ctx := Value.pair (capPairsVal15 assigned) (.nat d)
  let f := reversalFlag15 assigned d
  let env0 := [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,.nat n]
  let envA := natsVal (anchors.map Fin.val)::env0
  let envP := capPairsVal15 assigned::envA
  let envC := ctx::envP
  let envF := natsVal ((Costed.filterM f anchors).1.map Fin.val)::envC
  obtain ⟨ta,ha,hA⟩ := anchor_source_execution15 p code.h0 code.h14 code.h20 code.h303 code.h304 code.h100 code.h101
    g s hs he r
  obtain ⟨tp,hp,hP⟩ := assignment_source_execution15 p code.toAssignmentCode15 g s hs he r w d
  obtain ⟨tf,hf,hF⟩ := filter_loop_execution p 311 310 reversalFlagBody15 code.h311 code.h310
    (fun z : Fin n => Value.nat z.val) f anchors ctx (reversalFlagFactor15 p n d)
    (by intro z hz; exact reversal_flag_execution15 p code.h306 assigned (assignment_length15 g s r w d) d z)
  have hmapped : listVal (anchors.map (fun z => Value.nat z.val))=natsVal (anchors.map Fin.val) := by
    simp only [natsVal,List.map_map,Function.comp_def]
  have houtmap : listVal ((Costed.filterM f anchors).1.map (fun z => Value.nat z.val))=
      natsVal ((Costed.filterM f anchors).1.map Fin.val) := by
    simp only [natsVal,List.map_map,Function.comp_def]
  rw [hmapped,houtmap] at hf
  have haCall : Eval p env0 (.call 305 [.var 0,.var 1,.var 2,.var 5]) (natsVal (anchors.map Fin.val))
      (17+ta+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil env0))))) code.h305 ha
  have hpCall : Eval p envA (.call 309 [.var 1,.var 2,.var 3,.var 4,.var 5,.var 6]) (capPairsVal15 assigned)
      (34+tp+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envA))))))) code.h309 hp
  have hctx : Eval p envP (.pair (.var 0) (.var 6)) ctx 9 := Eval.pair (Eval.var rfl) (Eval.var rfl)
  have hfCall : Eval p envC (.call 311 [.var 2,.var 0]) (natsVal ((Costed.filterM f anchors).1.map Fin.val))
      (7+tf+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envC))) code.h311 hf
  have hfinish : Eval p envF (.pair (.var 7) (.var 0))
      (natsVal ((Sampling.reversalSeedsC g s r w d).1.map Fin.val)) 10 := by
    have hh := Eval.pair (Eval.var (p := p) (env := envF) (i := 7) rfl) (Eval.var (p := p) (env := envF) (i := 0) rfl)
    simpa only [Sampling.reversalSeedsC,anchors,assigned,f,reversalFlag15,natsVal,List.map_cons,listVal,List.foldr_cons] using hh
  have hAT : (Exec.anchorListC g s r).2≤(Sampling.reversalSeedsC g s r w d).2 := by
    simp only [Sampling.reversalSeedsC]; omega
  have hPT : (Exec.capacityAssignmentC g s r w d).2≤(Sampling.reversalSeedsC g s r w d).2 := by
    simp only [Sampling.reversalSeedsC]; omega
  have hFT : (Costed.filterM f anchors).2≤(Sampling.reversalSeedsC g s r w d).2 := by
    change (Costed.filterM f anchors).2≤(Exec.anchorListC g s r).2+(Exec.capacityAssignmentC g s r w d).2+(Costed.filterM f anchors).2+2
    omega
  have hpos : 1≤(Sampling.reversalSeedsC g s r w d).2 := by simp only [Sampling.reversalSeedsC]; omega
  have hApay := hA.trans (Nat.mul_le_mul_left (anchorFactor15 p n) hAT)
  have hPpay := hP.trans (Nat.mul_le_mul_left (assignmentFactor15 p n d) hPT)
  have hFpay := hF.trans (Nat.mul_le_mul_left (loopFactor p (reversalFlagFactor15 p n d)) hFT)
  have hsmall := Nat.mul_le_mul_left (10*p.length+200) hpos
  refine ⟨_,Eval.letE haCall (Eval.letE hpCall (Eval.letE hctx (Eval.letE hfCall hfinish))),?_⟩
  unfold reversalFactor15
  nlinarith

set_option maxHeartbeats 6000000 in
theorem reversalFactor_polynomial15 (p : Program) (n d : Nat) :
    reversalFactor15 p n d≤100000000000000000*(p.length+1)*(n+5)^16*(d.size+5)^4 := by
  let L := n+5
  let K := d.size+5
  let B := (p.length+1)*L^16*K^4
  have hL : 1≤L := by dsimp [L]; omega
  have hK : 1≤K := by dsimp [K]; omega
  have hK4 : 0<K^4 := by positivity
  have hScale : ∀ k : Nat, k≤16 → (p.length+1)*L^k≤B := by
    intro k hk
    have hn := Nat.mul_le_mul_left (p.length+1) (Nat.pow_le_pow_right hL hk)
    exact hn.trans (Nat.le_mul_of_pos_right _ hK4)
  have hPB : p.length+1≤B := by simpa using hScale 0 (by decide)
  have hB : 1≤B := by omega
  have ha := anchorFactor_polynomial15 p n
  have hc := assignmentFactor_polynomial15 p n d
  have hl := loadFactor_polynomial15 p n
  have hApay : anchorFactor15 p n≤1000000000*B :=
    ha.trans (by simpa only [L,Nat.mul_assoc] using Nat.mul_le_mul_left 1000000000 (hScale 8 (by decide)))
  have hCpay : assignmentFactor15 p n d≤100000000000000*B := by
    apply hc.trans
    have hn := Nat.mul_le_mul_right (K^4) (Nat.mul_le_mul_left (p.length+1)
      (Nat.pow_le_pow_right hL (by decide : 14≤16)))
    simpa only [B,L,K,Nat.mul_assoc] using Nat.mul_le_mul_left 100000000000000 hn
  have hLoadpay : loadFactor15 p n≤100000*B :=
    hl.trans (by simpa only [L,Nat.mul_assoc] using Nat.mul_le_mul_left 100000 (hScale 4 (by decide)))
  have hNK : L^3*K^3≤B := by
    have hm := Nat.mul_le_mul (Nat.pow_le_pow_right hL (by decide : 3≤16))
      (Nat.pow_le_pow_right hK (by decide : 3≤4))
    have hp : L^16*K^4≤(p.length+1)*(L^16*K^4) := Nat.le_mul_of_pos_left _ (by omega)
    exact hm.trans (by simpa only [B,Nat.mul_assoc] using hp)
  have hSum : L+K≤2*(L*K) := by
    have hlk : L≤L*K := Nat.le_mul_of_pos_right _ (by omega)
    have hkl : K≤L*K := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hRaw : d.size+n+3≤2*(L*K) := by
    have hsmall : d.size+n+3≤L+K := by dsimp [L,K]; omega
    exact hsmall.trans hSum
  have hCube := Nat.pow_le_pow_left hRaw 3
  have hEq : (2*(L*K))^3=8*(L^3*K^3) := by ring
  rw [hEq] at hCube
  have hCubePay := hCube.trans (Nat.mul_le_mul_left 8 hNK)
  have hThresh : thresholdTariff15 n d≤9*B := by unfold thresholdTariff15; omega
  have hFinish : reversalFactor15 p n d≤100000000000000000*B := by
    unfold reversalFactor15 loopFactor reversalFlagFactor15
    omega
  simpa only [B,L,K,Nat.mul_assoc] using hFinish

theorem reversal_length15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (r w : Fin n) (d : Nat) :
    (Sampling.reversalSeedsC g s r w d).1.length≤n+1 := by
  simp only [Sampling.reversalSeedsC,List.length_cons,Costed.filterM_value]
  exact Nat.add_le_add_right ((List.length_filter_le _ _).trans (anchor_length15 g s r)) 1

def capacityEntries15 : Program :=
  [(300,originFlagBody15),(301,originFilterBody15),(302,originBody15),
   (303,anchorFlagBody15),(304,anchorFilterBody15),(305,anchorBody15),
   (306,loadBody15),(307,pickBody15),(308,greedyBody15),(309,assignmentBody15),
   (310,reversalFlagBody15),(311,reversalFilterBody15),(312,reversalBody15)]

end SmallDiameterColoring.SIM14.Capacity15
