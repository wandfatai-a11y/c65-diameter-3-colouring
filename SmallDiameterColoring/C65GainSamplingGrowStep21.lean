import SmallDiameterColoring.C65GainSamplingGrowPrograms21

namespace SmallDiameterColoring.D3C65.Gain.SamplingRAM21
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 SIM14.Catalog20
open SamplingCost19 SamplingRAM20 Physical19 Physical20
open SmallDiameterColoring.C65.Geometry17
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def growGainDescPrice21 {n : Nat} (P : Program) (initial : Flat19 n) (rows : List (Route n×Nat))
    (k : Nat) (current : State n) (v : Fin n) (c : Color) : Nat :=
  (P.length+1)*(gainShortChildFee20 (phaseFlat21 initial current)+gainChildFee20 (phaseFlat21 initial current))+
    growGainPrice21 P initial rows k (shortChildC19 (phaseFlat21 initial current) v c).1.domains+
    growGainPrice21 P initial rows k (childC19 (phaseFlat21 initial current) v c).1.domains+
    scalarCeiling (n+3)+1000*(P.length+1)

theorem grow_gain_step_execution21 {n : Nat} (P : Program) (code : GrowGainCode21 P)
    (initial : Flat19 n) (rows : List (Route n×Nat)) (k : Nat)
    (recurse : ∀current : State n,current.length≤3*n→Restricts (sem current) (sem initial.domains)→
      BoundedRun P [pairsVal initial.tables,stateVal initial.domains,stateVal current,rowsVal20 rows,.nat n,.nat k]
        growGainBody21 (treeVal20 (growGain21 initial rows k current)) (growGainPrice21 P initial rows k current))
    (current : State n) (hc : current.length≤3*n) (restricted : Restricts (sem current) (sem initial.domains))
    (ht : initial.tables.length≤9*n*n) (hb : ∀z∈initial.tables,z.1≤3*n+3 ∧ z.2≤3*n+3)
    (fuel : k+1≤n+1) (v : Fin n) (c : Color) :
    BoundedRun P [optionEnc20 pivotColorVal20 (some (v,c)),.nat 0,.nat 0,pairsVal initial.tables,
        stateVal initial.domains,stateVal current,rowsVal20 rows,.nat n,.nat (k+1)] growGainDescBody21
      (treeVal20 (.step current v c (growGain21 initial rows k (shortChildC19 (phaseFlat21 initial current) v c).1.domains)
        (growGain21 initial rows k (childC19 (phaseFlat21 initial current) v c).1.domains)))
      (growGainDescPrice21 P initial rows k current v c) := by
  let J:=phaseFlat21 initial current
  let short:=(shortChildC19 J v c).1
  let long:=(childC19 J v c).1
  let left:=growGain21 initial rows k short.domains
  let right:=growGain21 initial rows k long.domains
  let env3:=[optionEnc20 pivotColorVal20 (some (v,c)),Value.nat 0,Value.nat 0,pairsVal initial.tables,
    stateVal initial.domains,stateVal current,rowsVal20 rows,Value.nat n,Value.nat (k+1)]
  let env4:=pivotColorVal20 (v,c)::env3
  let env5:=Value.nat k::env4
  let env6:=stateVal short.domains::env5
  let env7:=stateVal long.domains::env6
  let env8:=treeVal20 left::env7
  let env9:=treeVal20 right::env8
  have unwrap:BoundedRun P env3 (.fst (.var 0)) (pivotColorVal20 (v,c)) 2 := ⟨_,Eval.fst (Eval.var rfl),le_rfl⟩
  have predecessor:BoundedRun P env4 (.bin .sub (.var 9) (.lit 1)) (.nat k)
      (12+scalarCost .sub (k+1) 1) := by
    refine ⟨12+scalarCost .sub (k+1) 1,?_,le_rfl⟩
    simpa [evalOp,Nat.size_one] using Eval.bin .sub (Eval.var (p:=P) (env:=env4) (i:=9) rfl) (Eval.lit _ 1)
  have preserved:=grow_gain_preserves_children21 P code
  obtain ⟨ts,es,bs⟩:=gain_short_child_execution20 J v c hc ht hb
  obtain ⟨us,es',bus⟩:=eval_transport20 preserved.1 es
  have sCost:=bus.trans (Nat.mul_le_mul_left (P.length+1) bs)
  have aShort : Evals P env5 [.var 9,.var 7,.var 5,.fst (.var 1),.snd (.var 1)]
      [.nat n,stateVal current,pairsVal initial.tables,.nat v.val,.nat c.val] 36 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)))))
  have shortRun : BoundedRun P env5 (.fst (.call 9651 [.var 9,.var 7,.var 5,.fst (.var 1),.snd (.var 1)]))
      (stateVal short.domains) (36+(P.length+1)*gainShortChildFee20 J+P.length+2) := by
    refine ⟨36+us+P.length+2,?_,by omega⟩
    exact Eval.fst (Eval.call aShort code.h9651 es')
  obtain ⟨tl,el,bl⟩:=gain_child_execution20 J v c hc ht hb
  obtain ⟨ul,el',bul⟩:=eval_transport20 preserved.2 el
  have lCost:=bul.trans (Nat.mul_le_mul_left (P.length+1) bl)
  have aLong : Evals P env6 [.var 10,.var 8,.var 6,.fst (.var 2),.snd (.var 2)]
      [.nat n,stateVal current,pairsVal initial.tables,.nat v.val,.nat c.val] 41 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)))))
  have longRun : BoundedRun P env6 (.fst (.call 9648 [.var 10,.var 8,.var 6,.fst (.var 2),.snd (.var 2)]))
      (stateVal long.domains) (41+(P.length+1)*gainChildFee20 J+P.length+2) := by
    refine ⟨41+ul+P.length+2,?_,by omega⟩
    exact Eval.fst (Eval.call aLong code.h9648 el')
  have frames:=grow_gain_frames21 initial current v c hc restricted
  have aLeft : Evals P env7 [.var 7,.var 8,.var 1,.var 10,.var 11,.var 2]
      [pairsVal initial.tables,stateVal initial.domains,stateVal short.domains,rowsVal20 rows,.nat n,.nat k] 52 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))))
  have leftRun:=call_run20 aLeft code.h12001 (recurse short.domains frames.1.1 frames.1.2)
  have aRight : Evals P env8 [.var 8,.var 9,.var 1,.var 11,.var 12,.var 3]
      [pairsVal initial.tables,stateVal initial.domains,stateVal long.domains,rowsVal20 rows,.nat n,.nat k] 57 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))))))
  have rightRun:=call_run20 aRight code.h12001 (recurse long.domains frames.2.1 frames.2.2)
  have size2 : (2:Nat).size=2 := by simpa only [Nat.pow_one,Nat.reduceAdd] using (Nat.size_pow (n:=1))
  have result : BoundedRun P env9 growResultBody20 (treeVal20 (.step current v c left right)) 28 := by
    refine ⟨28,?_,le_rfl⟩
    simpa only [growResultBody20,treeVal20,size2,Nat.reduceAdd] using Eval.pair (Eval.lit (p:=P) env9 2)
      (Eval.pair (Eval.var (p:=P) (env:=env9) (i:=11) rfl)
        (Eval.pair (Eval.var (p:=P) (env:=env9) (i:=5) rfl)
          (Eval.pair (Eval.var (p:=P) (env:=env9) (i:=1) rfl) (Eval.var (p:=P) (env:=env9) (i:=0) rfl))))
  have run:=let_run20 unwrap (let_run20 predecessor (let_run20 shortRun (let_run20 longRun
    (let_run20 leftRun (let_run20 rightRun result)))))
  have fee : scalarCost .sub (k+1) 1≤scalarCeiling (n+3) := by
    apply scalarCost_bound <;> (try simp only [evalOp]) <;> omega
  refine weaken_run20 (by simpa only [growGainDescBody21,env3,env4,env5,env6,env7,env8,env9,J,short,long,left,right] using run) ?_
  unfold growGainDescPrice21
  dsimp only [J,short,long,left,right] at *
  nlinarith only [fee]

end SmallDiameterColoring.D3C65.Gain.SamplingRAM21
