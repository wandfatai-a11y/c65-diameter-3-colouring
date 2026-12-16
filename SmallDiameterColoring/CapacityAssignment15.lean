import SmallDiameterColoring.CapacityGreedy15
import SmallDiameterColoring.FamilyConstructionCost09

namespace SmallDiameterColoring.SIM14.Capacity15

open Propagation Arithmetic Family15

def assignmentBody15 : Expr :=
  .letE (.call 302 [.var 1,.var 3,.var 5])
    (.letE (.call 305 [.var 1,.var 2,.var 3,.var 6])
      (.call 308 [.var 2,.var 3,.var 4,.var 5,.var 6,.var 0,.var 1,.var 7]))
def assignmentFactor15 (p : Program) (n d : Nat) :=
  originFactor15 p n+anchorFactor15 p n+greedyStep15 p n d*(n+1)+10*p.length+200

structure AssignmentCode15 (p : Program) : Prop extends IncidenceCode15 p where
  h300 : lookup p 300=some originFlagBody15
  h301 : lookup p 301=some originFilterBody15
  h302 : lookup p 302=some originBody15
  h303 : lookup p 303=some anchorFlagBody15
  h304 : lookup p 304=some anchorFilterBody15
  h305 : lookup p 305=some anchorBody15
  h306 : lookup p 306=some loadBody15
  h307 : lookup p 307=some pickBody15
  h308 : lookup p 308=some greedyBody15

theorem origin_length15 {n : Nat} (s : Exec.State n) (w : Fin n) : (Exec.originListC s w).1.length≤n := by
  rw [(Exec.originListC_spec s w).1]
  exact (List.length_filter_le _ _).trans (by simp)
theorem anchor_length15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (r : Fin n) :
    (Exec.anchorListC g s r).1.length≤n := by
  rw [(Exec.anchorListC_spec g s r).1]
  exact (List.length_filter_le _ _).trans (by simp)

set_option maxHeartbeats 4000000 in
theorem assignment_source_execution15 {n : Nat} (p : Program) (code : AssignmentCode15 p)
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (r w : Fin n) (d : Nat) :
    BoundedRun p [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,.nat n] assignmentBody15
      (capPairsVal15 (Exec.capacityAssignmentC g s r w d).1)
      (assignmentFactor15 p n d*(Exec.capacityAssignmentC g s r w d).2) := by
  let origins := (Exec.originListC s w).1
  let anchors := (Exec.anchorListC g s r).1
  let env0 := [edgesVal g,stateVal s,.nat r.val,.nat w.val,.nat d,.nat n]
  let envO := natsVal (origins.map Fin.val)::env0
  let envA := natsVal (anchors.map Fin.val)::envO
  obtain ⟨tO,ho,hO⟩ := origin_source_execution15 p code.h0 code.h14 code.h20 code.h300 code.h301
    code.h100 code.h101 s hs w
  obtain ⟨ta,ha,hA⟩ := anchor_source_execution15 p code.h0 code.h14 code.h20 code.h303 code.h304
    code.h100 code.h101 g s hs he r
  obtain ⟨tg,hg,hG⟩ := greedy_source_execution15 p code.toIncidenceCode15 code.h306 code.h307 code.h308
    g s hs he r w d anchors origins (anchor_length15 g s r) (origin_length15 s w)
  have hoCall : Eval p env0 (.call 302 [.var 1,.var 3,.var 5]) (natsVal (origins.map Fin.val))
      (16+tO+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env0)))) code.h302 ho
  have haCall : Eval p envO (.call 305 [.var 1,.var 2,.var 3,.var 6]) (natsVal (anchors.map Fin.val))
      (21+ta+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.nil envO))))) code.h305 ha
  have hgCall : Eval p envA (.call 308 [.var 2,.var 3,.var 4,.var 5,.var 6,.var 0,.var 1,.var 7])
      (capPairsVal15 (Exec.capacityAssignmentC g s r w d).1) (45+tg+p.length+1) :=
    Eval.call (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil envA))))))))) code.h308 hg
  have hSourceO : (Exec.originListC s w).2≤(Exec.capacityAssignmentC g s r w d).2 := by
    simp only [Exec.capacityAssignmentC]
    omega
  have hSourceA : (Exec.anchorListC g s r).2≤(Exec.capacityAssignmentC g s r w d).2 := by
    simp only [Exec.capacityAssignmentC]
    omega
  have hp : 1≤(Exec.capacityAssignmentC g s r w d).2 := by simp only [Exec.capacityAssignmentC]; omega
  have hOpay := hO.trans (Nat.mul_le_mul_left (originFactor15 p n) hSourceO)
  have hApay := hA.trans (Nat.mul_le_mul_left (anchorFactor15 p n) hSourceA)
  have hGbound := hG.trans (Nat.mul_le_mul_left (greedyStep15 p n d)
    (show origins.length+1≤n+1 by simpa only [origins] using Nat.add_le_add_right (origin_length15 s w) 1))
  have hGpay := hGbound.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (greedyStep15 p n d*(n+1)) hp)
  have hsmall := Nat.mul_le_mul_left (10*p.length+200) hp
  refine ⟨_,Eval.letE hoCall (Eval.letE haCall hgCall),?_⟩
  unfold assignmentFactor15
  nlinarith

theorem assignment_length15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (r w : Fin n) (d : Nat) :
    (Exec.capacityAssignmentC g s r w d).1.length≤n := by
  simp only [Exec.capacityAssignmentC]
  rw [Capacity.greedyMC_value]
  exact (Capacity.greedy_length _ _ _ _).trans (origin_length15 s w)

set_option maxHeartbeats 6000000 in
theorem assignmentFactor_polynomial15 (p : Program) (n d : Nat) :
    assignmentFactor15 p n d≤100000000000000*(p.length+1)*(n+5)^14*(d.size+5)^4 := by
  have ho := originFactor_polynomial15 p n
  have ha := anchorFactor_polynomial15 p n
  have hg := greedyStep_polynomial15 p n d
  have hm : assignmentFactor15 p n d≤1000000000*(p.length+1)*(n+5)^8+
      1000000000*(p.length+1)*(n+5)^8+
      (1000000000000*(p.length+1)*(n+5)^12*(d.size+5)^4)*(n+1)+10*p.length+200 := by
    unfold assignmentFactor15
    gcongr
  apply hm.trans
  ring_nf
  omega

end SmallDiameterColoring.SIM14.Capacity15
