import SmallDiameterColoring.C65GainTerminalData20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.SAT SIM14.Propagation Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def cellFee20 (n : Nat) : Nat := memFactor gainTerminalProgram20 (3*n+3)+
  4*(1+(3*(3*n+3)+1)^3)+gainTerminalProgram20.length+100

theorem cell_execution20 {n : Nat} (s : Flat19 n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3) (m : ClosureMove n) :
    BoundedRun gainTerminalProgram20 [pairsVal s.tables,quadVal19 m] tableCellBody20
      (boolVal (tableQueryC19 s m.1 m.2.2.1 m.2.1 m.2.2.2).1) (cellFee20 n*(s.tables.length+1)) := by
  let p:=gainTerminalProgram20
  let env:=[pairsVal s.tables,quadVal19 m]
  let u:=m.1.val;let a:=m.2.1.val;let v:=m.2.2.1.val;let b:=m.2.2.2.val
  let keyU:=atomKey19 m.1 m.2.1;let keyV:=atomKey19 m.2.2.1 m.2.2.2
  have hu:=m.1.isLt;have ha:=m.2.1.isLt;have hv:=m.2.2.1.isLt;have hb:=m.2.2.2.isLt
  have size3 : (3:Nat).size=2 := by change Nat.size (Nat.bit true 1)=2;rw [Nat.size_bit (by decide),Nat.size_one]
  have key0 : Eval p env (keyExpr19 (.fst (.fst (.var 1))) (.snd (.fst (.var 1)))) (.nat keyU)
      (11+scalarCost .mul 3 u+scalarCost .add (3*u) a) := by
    have wordU : Eval p env (.fst (.fst (.var 1))) (.nat u) 4:=Eval.fst (Eval.fst (Eval.var rfl))
    have wordA : Eval p env (.snd (.fst (.var 1))) (.nat a) 4:=Eval.snd (Eval.fst (Eval.var rfl))
    convert Eval.bin BinOp.add (Eval.bin BinOp.mul (Eval.lit env 3) wordU) wordA using 1 <;>
      simp only [keyExpr19,keyU,atomKey19,u,a,evalOp,size3] <;> omega
  have key1 : Eval p env (keyExpr19 (.fst (.snd (.var 1))) (.snd (.snd (.var 1)))) (.nat keyV)
      (11+scalarCost .mul 3 v+scalarCost .add (3*v) b) := by
    have wordV : Eval p env (.fst (.snd (.var 1))) (.nat v) 4:=Eval.fst (Eval.snd (Eval.var rfl))
    have wordB : Eval p env (.snd (.snd (.var 1))) (.nat b) 4:=Eval.snd (Eval.snd (Eval.var rfl))
    convert Eval.bin BinOp.add (Eval.bin BinOp.mul (Eval.lit env 3) wordV) wordB using 1 <;>
      simp only [keyExpr19,keyV,atomKey19,v,b,evalOp,size3] <;> omega
  obtain ⟨tm,mem,memCost⟩:=memPair_body_execution p rfl (keyU,keyV) s.tables (3*n+3)
    (by dsimp only [keyU,keyV,atomKey19];omega) bound
  have args : Evals p env [.pair
        (keyExpr19 (.fst (.fst (.var 1))) (.snd (.fst (.var 1))))
        (keyExpr19 (.fst (.snd (.var 1))) (.snd (.snd (.var 1)))),.var 0]
      [pairVal (keyU,keyV),pairsVal s.tables]
      (27+scalarCost .mul 3 u+scalarCost .add (3*u) a+scalarCost .mul 3 v+scalarCost .add (3*v) b) := by
    have all:=Evals.cons (Eval.pair key0 key1) (Evals.cons (Eval.var (p:=p) (env:=env) (i:=0) rfl) (Evals.nil _))
    convert all using 1 <;> first | rfl | omega
  have run:=Eval.call args (show lookup p 0=some memPairBody from rfl) mem
  refine ⟨27+scalarCost .mul 3 u+scalarCost .add (3*u) a+scalarCost .mul 3 v+scalarCost .add (3*v) b+tm+p.length+1,?_,?_⟩
  · exact run
  · have mu:=Arithmetic.scalarCost_bound .mul 3 u (3*n+3) (by omega) (by dsimp [u];omega) (by simp only [evalOp];dsimp [u];omega)
    have au:=Arithmetic.scalarCost_bound .add (3*u) a (3*n+3) (by dsimp [u];omega) (by dsimp [a];omega) (by simp only [evalOp];dsimp [u,a];omega)
    have mv:=Arithmetic.scalarCost_bound .mul 3 v (3*n+3) (by omega) (by dsimp [v];omega) (by simp only [evalOp];dsimp [v];omega)
    have av:=Arithmetic.scalarCost_bound .add (3*v) b (3*n+3) (by dsimp [v];omega) (by dsimp [b];omega) (by simp only [evalOp];dsimp [v,b];omega)
    have cost:=memC_bound (keyU,keyV) s.tables
    have paid:=memCost.trans (Nat.mul_le_mul_left (memFactor p (3*n+3)) cost)
    unfold cellFee20
    change _≤(memFactor p (3*n+3)+4*(1+(3*(3*n+3)+1)^3)+p.length+100)*(s.tables.length+1)
    nlinarith

def gainClauseFee20 (n : Nat) : Nat := 2*viewTime15 gainTerminalProgram20 n+4*gainTerminalProgram20.length+30000

theorem gain_clause_execution20 {n : Nat} (s : Flat19 n) (hs : s.domains.length≤3*n) (m : ClosureMove n) :
    BoundedRun gainTerminalProgram20 [stateVal s.domains,pairsVal s.tables,quadVal19 m] gainClauseBody20
      (clauseVal (clauseFlat20 s m)) (gainClauseFee20 n) := by
  let p:=gainTerminalProgram20
  let dU:=TwoSAT.view s.domains m.1
  let dV:=TwoSAT.view s.domains m.2.2.1
  let atomU:=TwoSAT.avoid dU m.1 m.2.1
  let atomV:=TwoSAT.avoid dV m.2.2.1 m.2.2.2
  let env0:=[stateVal s.domains,pairsVal s.tables,quadVal19 m]
  let env1:=domainVal dU::env0
  let env2:=atomVal atomU::env1
  let env3:=domainVal dV::env2
  let env4:=atomVal atomV::env3
  obtain ⟨tu,viewU,uCost⟩:=view_source_execution15 p rfl s.domains hs m.1
  rw [(TwoSAT.viewC_spec _ _).1] at viewU
  obtain ⟨tv,viewV,vCost⟩:=view_source_execution15 p rfl s.domains hs m.2.2.1
  rw [(TwoSAT.viewC_spec _ _).1] at viewV
  obtain ⟨ta,avoidU,aCost⟩:=avoid_source_execution15 p dU m.1 m.2.1
  rw [(TwoSAT.avoidC_spec _ _ _).1] at avoidU
  obtain ⟨tb,avoidV,bCost⟩:=avoid_source_execution15 p dV m.2.2.1 m.2.2.2
  rw [(TwoSAT.avoidC_spec _ _ _).1] at avoidV
  have viewArgsU : Evals p env0 [.var 0,.fst (.fst (.var 2))] [stateVal s.domains,.nat m.1.val] 9 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.fst (Eval.var rfl))) (Evals.nil _))
  have callViewU:=Eval.call viewArgsU (show lookup p 174=some viewBody15 from rfl) viewU
  have avoidArgsU : Evals p env1 [.var 0,.fst (.fst (.var 3)),.snd (.fst (.var 3))]
      [domainVal dU,.nat m.1.val,.nat m.2.1.val] 17 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.fst (Eval.var rfl)))
      (Evals.cons (Eval.snd (Eval.fst (Eval.var rfl))) (Evals.nil _)))
  have callAvoidU:=Eval.call avoidArgsU (show lookup p 175=some avoidBody15 from rfl) avoidU
  have viewArgsV : Evals p env2 [.var 2,.fst (.snd (.var 4))] [stateVal s.domains,.nat m.2.2.1.val] 13 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.nil _))
  have callViewV:=Eval.call viewArgsV (show lookup p 174=some viewBody15 from rfl) viewV
  have avoidArgsV : Evals p env3 [.var 0,.fst (.snd (.var 5)),.snd (.snd (.var 5))]
      [domainVal dV,.nat m.2.2.1.val,.nat m.2.2.2.val] 21 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.snd (Eval.snd (Eval.var rfl))) (Evals.nil _)))
  have callAvoidV:=Eval.call avoidArgsV (show lookup p 175=some avoidBody15 from rfl) avoidV
  have returned : Eval p env4 (.pair (.var 2) (.var 0)) (clauseVal (clauseFlat20 s m)) 5 :=
    Eval.pair (Eval.var rfl) (Eval.var rfl)
  have run:=Eval.letE callViewU (Eval.letE callAvoidU (Eval.letE callViewV (Eval.letE callAvoidV returned)))
  refine ⟨(9+tu+p.length+1)+((17+ta+p.length+1)+((13+tv+p.length+1)+((21+tb+p.length+1)+5+1)+1)+1)+1,?_,?_⟩
  · exact run
  · unfold gainClauseFee20
    change _≤2*viewTime15 p n+4*p.length+30000
    omega

end SmallDiameterColoring.D3C65.Gain.Physical20
