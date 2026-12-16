import SmallDiameterColoring.C65GainServedRAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Family15 Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gainServedCountFee20 (n count : Nat) : Nat :=
  10000000000*(gainChooseProgram20.length+1)*(n+5)^11+gainServedFilterTime20 n count+
    lengthFactor gainChooseProgram20 n*(n+1)+3*gainChooseProgram20.length+100

theorem gain_served_count_execution20 {n : Nat} (J : Flat19 n) (hl : J.domains.length≤3*n)
    (targets : List (Fin n)) (hlen : targets.length≤n) :
    BoundedRun gainChooseProgram20 [.nat n,stateVal J.domains,natsVal (targets.map Fin.val)] gainServedCountBody20
      (.nat (gainHitCount20 J targets)) (gainServedCountFee20 n targets.length) := by
  let code:=gainChooseProgram20
  let served:=gainServedTargets20 J targets
  let env0:=[Value.nat n,stateVal J.domains,natsVal (targets.map Fin.val)]
  let env1:=boolVal (rejected (decode19 J))::env0
  let env2:=natsVal (served.map Fin.val)::env1
  obtain ⟨tr,rejectRun,rCost⟩:=reject_source_execution code rfl rfl rfl rfl rfl J.domains
  have sourceCost : (Exec.rejectC J.domains).2≤n*(9*n+14)+n+3 := by
    have old:=(Exec.rejectC_spec J.domains).2
    have paid:=Nat.mul_le_mul_left n (show 3*J.domains.length+14≤9*n+14 by omega)
    omega
  have rBound:=((rCost.trans (Nat.mul_le_mul_left (rejectFactor code n) sourceCost)).trans (rejectionTime_polynomial15 code n))
  rw [(Exec.rejectC_spec J.domains).1,flat_reject_source20] at rejectRun
  have rArgs : Evals code env0 [.var 1,.var 0] [stateVal J.domains,.nat n] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have rCall:=Eval.call rArgs (show lookup code 12=some rejectBody from rfl) rejectRun
  obtain ⟨tf,filtered,fCost⟩:=gain_served_filter_execution20 J hl targets
  have fArgs : Evals code env1 [.var 3,.pair (.var 0) (.var 2)]
      [natsVal (targets.map Fin.val),gainServesContext20 J] 12 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.nil _))
  have fCall:=Eval.call fArgs (show lookup code 9654=some (filterLoopBody 9654 9653) from rfl) filtered
  have lengthRun:=length_body_execution code (show lookup code 287=some lengthBody from rfl) (served.map (fun u => Value.nat u.val))
  simp only [List.length_map] at lengthRun
  have lengthPhysical : Eval code [natsVal (served.map Fin.val)] lengthBody (.nat served.length) (lengthTime code served.length) := by
    simpa only [natsVal,List.map_map,Function.comp_def] using lengthRun
  have lArgs : Evals code env2 [.var 0] [natsVal (served.map Fin.val)] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have lCall:=Eval.call lArgs (show lookup code 287=some lengthBody from rfl) lengthPhysical
  have size : served.length≤n := (List.length_filter_le _ _).trans hlen
  have factor : lengthFactor code served.length≤lengthFactor code n := by
    unfold lengthFactor
    exact Nat.add_le_add_left (Arithmetic.scalarCeiling_mono _ _ size) (code.length+20)
  have lengthCost:=(lengthTime_bound code served.length).trans
    (Nat.mul_le_mul factor (Nat.add_le_add_right size 1))
  refine ⟨(6+tr+code.length+1)+((12+tf+code.length+1)+(3+lengthTime code served.length+code.length+1)+1)+1,
    Eval.letE rCall (Eval.letE fCall lCall),?_⟩
  unfold gainServedCountFee20
  dsimp only [code] at *
  omega

theorem gain_served_count_polynomial20 (n count : Nat) (hlen : count≤n) :
    gainServedCountFee20 n count≤10^30*(n+10)^14 := by
  have len : gainChooseProgram20.length=122:=rfl
  have larger : gainServedCountFee20 n count≤gainServedCountFee20 n n := by
    unfold gainServedCountFee20 gainServedFilterTime20
    gcongr
  apply larger.trans
  unfold gainServedCountFee20 gainServedFilterTime20 gainServesTime20 loopFactor ternaryTime15
    muScanStep lengthFactor memFactor eqBudget Arithmetic.scalarCeiling
  rw [len]
  ring_nf
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
