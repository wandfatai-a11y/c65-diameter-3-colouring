import SmallDiameterColoring.C65SamplingControl20
import SmallDiameterColoring.C65ForestCounting18

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 Controller18
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def treeExitsBody20 : Expr := .ite (.bin .eq (.fst (.var 0)) (.lit 0)) .nil
  (.ite (.bin .eq (.fst (.var 0)) (.lit 1)) (.pair (.snd (.var 0)) .nil)
    (.letE (.call 9860 [.fst (.snd (.snd (.snd (.var 0)))),.nil])
      (.letE (.call 9860 [.snd (.snd (.snd (.snd (.var 1)))),.nil])
        (.call 100 [.var 1,.var 0]))))

def treeExitsFactor20 (P : Program) : Nat := 100000*(P.length+1)

private theorem tag_execution20 (P : Program) (x d : Nat) (hx : x≤2) (hd : d≤1) (tail : Value) :
    BoundedRun P [.pair (.nat x) tail,.nil] (.bin .eq (.fst (.var 0)) (.lit d))
      (.nat (evalOp .eq x d)) (scalarCeiling 2+10) := by
  have fee : scalarCost .eq x d≤scalarCeiling 2 :=
    scalarCost_bound .eq x d 4 (by omega) (by omega) (by simp only [evalOp];split <;> omega)
  have size : d.size≤1 := (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=d))).trans hd
  refine ⟨3+d.size+scalarCost .eq x d,?_,by omega⟩
  convert (Eval.bin .eq (Eval.fst (Eval.var (p:=P) (env:=[.pair (.nat x) tail,.nil]) (i:=0) rfl)) (Eval.lit _ d)) using 1 <;> omega

private theorem tree_exits_price20 (K L R len tl tr t0 t1 : Nat)
    (bl : tl≤100000*(K+1)*(L+1)^2) (br : tr≤100000*(K+1)*(R+1)^2)
    (hl : len≤L) (b0 : t0≤2208) (b1 : t1≤2208) :
    t0+(t1+((9+tl+K+1)+((10+tr+K+1)+(6+(6+len*(K+14))+K+1)+1)+1)+1)+1≤
      100000*(K+1)*(1+L+R+1)^2 := by
  have copy:=Nat.mul_le_mul_right (K+14) hl
  have cross:=Nat.zero_le (L*R*(K+1))
  have lp:=Nat.zero_le (L*(K+1))
  have rp:=Nat.zero_le (R*(K+1))
  nlinarith

theorem tree_exits_length20 {n : Nat} (tree : PhaseTree18 n) : tree.exits.length≤tree.addresses.length := by
  have a:=tree_exit_count18 tree
  have b:=tree_all_nodes18 tree
  omega

theorem tree_exits_execution20 {n : Nat} (P : Program) (h100 : lookup P 100=some appendBody)
    (h9860 : lookup P 9860=some treeExitsBody20) (tree : PhaseTree18 n) :
    BoundedRun P [treeVal20 tree,.nil] treeExitsBody20 (statesVal15 tree.exits)
      (treeExitsFactor20 P*(tree.addresses.length+1)^2) := by
  induction tree with
  | rejected s =>
    obtain ⟨t,test,bound⟩:=tag_execution20 P 0 0 (by decide) (by decide) (stateVal s)
    have cond : Eval P [treeVal20 (.rejected s),.nil] (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat 1) t := by
      simpa only [treeVal20,evalOp,ite_true] using test
    refine ⟨t+1+1+1,?_,?_⟩
    · simpa only [treeExitsBody20,PhaseTree18.exits,statesVal15,Nat.size_one] using
        (Eval.ite_pos (no:=.ite (.bin .eq (.fst (.var 0)) (.lit 1)) (.pair (.snd (.var 0)) .nil)
          (.letE (.call 9860 [.fst (.snd (.snd (.snd (.var 0)))),.nil])
            (.letE (.call 9860 [.snd (.snd (.snd (.snd (.var 1)))),.nil]) (.call 100 [.var 1,.var 0]))))
          (by decide : (1:Nat)≠0) cond (Eval.nil _))
    · simp only [PhaseTree18.addresses,List.length_singleton,treeExitsFactor20,scalarCeiling] at *
      omega
  | exit s =>
    obtain ⟨t0,test0,b0⟩:=tag_execution20 P 1 0 (by decide) (by decide) (stateVal s)
    obtain ⟨t1,test1,b1⟩:=tag_execution20 P 1 1 (by decide) (by decide) (stateVal s)
    have cond0 : Eval P [treeVal20 (.exit s),.nil] (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat 0) t0 := by
      simpa only [treeVal20,evalOp,ite_false,one_ne_zero] using test0
    have cond1 : Eval P [treeVal20 (.exit s),.nil] (.bin .eq (.fst (.var 0)) (.lit 1)) (.nat 1) t1 := by
      simpa only [treeVal20,evalOp,ite_true] using test1
    have leaf : Eval P [treeVal20 (.exit s),.nil] (.pair (.snd (.var 0)) .nil) (statesVal15 [s]) 4 :=
      Eval.pair (Eval.snd (Eval.var rfl)) (Eval.nil _)
    have inner:=Eval.ite_pos (no:=.letE (.call 9860 [.fst (.snd (.snd (.snd (.var 0)))),.nil])
      (.letE (.call 9860 [.snd (.snd (.snd (.snd (.var 1)))),.nil]) (.call 100 [.var 1,.var 0])))
      (by decide : (1:Nat)≠0) cond1 leaf
    refine ⟨t0+(t1+4+1+1)+1,?_,?_⟩
    · simpa only [treeExitsBody20,PhaseTree18.exits,Nat.size_one] using Eval.ite_zero (yes:=.nil) cond0 inner
    · simp only [PhaseTree18.addresses,List.length_singleton,treeExitsFactor20,scalarCeiling] at *
      omega
  | step s v c left right ihl ihr =>
    obtain ⟨tl,el,bl⟩:=ihl
    obtain ⟨tr,er,br⟩:=ihr
    let tree:=PhaseTree18.step s v c left right
    let payload:=Value.pair (stateVal s) (.pair (pivotColorVal20 (v,c)) (.pair (treeVal20 left) (treeVal20 right)))
    let env0:=[treeVal20 tree,Value.nil]
    let env1:=statesVal15 left.exits::env0
    let env2:=statesVal15 right.exits::env1
    obtain ⟨t0,test0,b0⟩:=tag_execution20 P 2 0 (by decide) (by decide) payload
    obtain ⟨t1,test1,b1⟩:=tag_execution20 P 2 1 (by decide) (by decide) payload
    have cond0 : Eval P env0 (.bin .eq (.fst (.var 0)) (.lit 0)) (.nat 0) t0 := by
      simpa only [env0,tree,treeVal20,payload,evalOp,ite_false,OfNat.ofNat_ne_zero] using test0
    have cond1 : Eval P env0 (.bin .eq (.fst (.var 0)) (.lit 1)) (.nat 0) t1 := by
      simpa only [env0,tree,treeVal20,payload,evalOp,ite_false,OfNat.ofNat_ne_one] using test1
    have al : Evals P env0 [.fst (.snd (.snd (.snd (.var 0)))),.nil] [treeVal20 left,.nil] 9 :=
      Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.cons (Eval.nil _) (Evals.nil _))
    have ar : Evals P env1 [.snd (.snd (.snd (.snd (.var 1)))),.nil] [treeVal20 right,.nil] 10 :=
      Evals.cons (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.cons (Eval.nil _) (Evals.nil _))
    have aa : Evals P env2 [.var 1,.var 0] [statesVal15 left.exits,statesVal15 right.exits] 6 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have appendRun:=append_body_execution P h100 (left.exits.map stateVal) (right.exits.map stateVal)
    simp only [List.length_map,←List.map_append] at appendRun
    have body:=Eval.letE (Eval.call al h9860 el) (Eval.letE (Eval.call ar h9860 er) (Eval.call aa h100 appendRun))
    have run:=Eval.ite_zero (yes:=.nil) cond0 (Eval.ite_zero (yes:=.pair (.snd (.var 0)) .nil) cond1 body)
    refine ⟨t0+(t1+((9+tl+P.length+1)+((10+tr+P.length+1)+(6+appendTime P left.exits.length+P.length+1)+1)+1)+1)+1,?_,?_⟩
    · simpa only [treeExitsBody20,PhaseTree18.exits,tree,statesVal15] using run
    · have len:=tree_exits_length20 left
      have count : tree.addresses.length=1+left.addresses.length+right.addresses.length := by
        simp only [tree,PhaseTree18.addresses,List.length_cons,List.length_append,List.length_map];omega
      rw [count]
      exact tree_exits_price20 P.length left.addresses.length right.addresses.length left.exits.length tl tr t0 t1
        bl br len b0 b1

end SmallDiameterColoring.D3C65.SamplingRAM20
