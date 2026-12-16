import SmallDiameterColoring.C65OrdinaryB3Best20

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem exists_hit_iff_dest3_20 {n : Nat} (G : EGraph n) (s : State n) (v u : Fin n) :
    (∃c,Hit3 G s v c u) ↔ Dest3 G s v u := by
  constructor
  · rintro ⟨c,x,y,path,color⟩;exact ⟨x,y,path⟩
  · rintro ⟨x,y,path⟩
    obtain ⟨c,color⟩ := favorable_exists s x y path.2.2.2.1 path.2.2.2.2.1
    exact ⟨c,x,y,path,color⟩

def dest3Body20 : Expr := anyColorsExpr20 (fun c => .call 9306 [.var 0,.var 1,.var 2,.lit c.val,.var 3,.var 4])
def dest3Time20 (p : Program) (n L : Nat) : Nat := 3*hit3Time20 p n L+3*p.length+100

private theorem or_dest_run20 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (orExpr20 a b) (boolVal (x||y)) (A+B+6) := by
  obtain ⟨ta,ha,hA⟩ := ha;obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=.lit 1) ha hb,by omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=b) (by decide) ha (Eval.lit env 1),by simp;omega⟩

theorem dest3_execution20 {n : Nat} (p : Program) (code : ServesCode20 p)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v u : Fin n) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat n] dest3Body20
      (boolVal (decide (Dest3 G s v u))) (dest3Time20 p n s.length) := by
  let env := [edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat n]
  have casesRun (c : Color) : BoundedRun p env (.call 9306 [.var 0,.var 1,.var 2,.lit c.val,.var 3,.var 4])
      (boolVal (decide (Hit3 G s v c u))) (hit3Time20 p n s.length+p.length+26) := by
    obtain ⟨t,ht,hT⟩ := hit3_execution20 p code.h0 code.h14 code.h20 code.h25
      code.hFav code.hB3 code.hPair code.hY code.hX code.hOuter code.h100 code.h101 G s hs he v c u
    have args : Evals p env [.var 0,.var 1,.var 2,.lit c.val,.var 3,.var 4]
        [edgesVal G,stateVal s,.nat v.val,.nat c.val,.nat u.val,.nat n] (c.val.size+23) := by
      have raw := Evals.cons (Eval.var (p:=p) (show env[0]?=some (edgesVal G) from rfl))
        (Evals.cons (Eval.var (show env[1]?=some (stateVal s) from rfl))
          (Evals.cons (Eval.var (show env[2]?=some (.nat v.val) from rfl))
            (Evals.cons (Eval.lit env c.val) (Evals.cons (Eval.var (show env[3]?=some (.nat u.val) from rfl))
              (Evals.cons (Eval.var (show env[4]?=some (.nat n) from rfl)) (Evals.nil env))))))
      convert raw using 1 <;> omega
    refine ⟨c.val.size+23+t+p.length+1,Eval.call args code.hHit ht,?_⟩
    have size : c.val.size≤2 := Nat.size_le.mpr (by have := c.isLt;norm_num;omega)
    omega
  obtain ⟨t,ht,hT⟩ := or_dest_run20 (or_dest_run20 (casesRun 0) (casesRun 1)) (casesRun 2)
  have value : anyColors20 (fun c => decide (Hit3 G s v c u))=decide (Dest3 G s v u) := by
    apply Bool.eq_iff_iff.mpr
    rw [any_colors_true20,decide_eq_true_eq]
    simp only [decide_eq_true_eq]
    exact exists_hit_iff_dest3_20 G s v u
  refine ⟨t,?_,?_⟩
  · change Eval p env dest3Body20 (boolVal (anyColors20 (fun c => decide (Hit3 G s v c u)))) t at ht
    rw [value] at ht
    exact ht
  · unfold dest3Time20
    omega
def destTargetBody20 : Expr := .call 9322 [contextField 0,contextField 1,contextField 2,.var 0,contextField 4]
def destTargetFilterBody20 : Expr := filterLoopBody 9324 9323

def destTargetFilterTime20 (p : Program) (n L k : Nat) : Nat := loopFactor p (dest3Time20 p n L+p.length+34)*(5*k+1)

theorem dest_target_execution20 {n : Nat} (p : Program) (code : ServesCode20 p) (hdest : lookup p 9322=some dest3Body20)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) (c : Color) (u : Fin n) :
    BoundedRun p [.nat u.val,targetContext20 G s v c] destTargetBody20
      (boolVal (decide (Dest3 G s v u))) (dest3Time20 p n s.length+p.length+34) := by
  let env := [.nat u.val,targetContext20 G s v c]
  obtain ⟨t,ht,hT⟩ := dest3_execution20 p code G s hs he v u
  have args : Evals p env [contextField 0,contextField 1,contextField 2,.var 0,contextField 4]
      [edgesVal G,stateVal s,.nat v.val,.nat u.val,.nat n] 26 := Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Evals.nil env)))))
  exact ⟨26+t+p.length+1,Eval.call args hdest ht,by omega⟩

theorem dest_target_filter_execution20 {n : Nat} (p : Program) (code : ServesCode20 p) (hdest : lookup p 9322=some dest3Body20)
    (ha : lookup p 9323=some destTargetBody20) (hf : lookup p 9324=some destTargetFilterBody20)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v : Fin n) (c : Color) (targets : List (Fin n)) :
    BoundedRun p [listVal (targets.map fun u => .nat u.val),targetContext20 G s v c] destTargetFilterBody20
      (listVal ((targets.filter (fun u => decide (Dest3 G s v u))).map fun u => .nat u.val))
      (destTargetFilterTime20 p n s.length targets.length) := by
  let f := fun u : Fin n => (decide (Dest3 G s v u),1)
  obtain ⟨t,ht,hT⟩ := filter_loop_execution p 9324 9323 destTargetBody20 hf ha
    (fun u : Fin n => Value.nat u.val) f targets (targetContext20 G s v c) (dest3Time20 p n s.length+p.length+34)
    (fun u _ => by simpa only [f,Nat.mul_one] using dest_target_execution20 p code hdest G s hs he v c u)
  have count := Costed.filterM_bound f targets 1 (by intro u hu;rfl)
  refine ⟨t,?_,?_⟩
  · simpa only [destTargetFilterBody20,Costed.filterM_value,f] using ht
  · exact hT.trans (Nat.mul_le_mul_left _ (by omega : (Costed.filterM f targets).2≤5*targets.length+1))

def destTargetCountBody20 : Expr := .letE (.call 9324 [.var 4,exprList [.var 0,.var 1,.var 2,.var 3,.var 5]]) (.call 287 [.var 0])

def destTargetCount20 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (targets : List (Fin n)) : Nat :=
  (targets.filter (fun u => decide (Dest3 G s v u))).length

def destTargetCountTime20 (p : Program) (n L k : Nat) : Nat :=
  destTargetFilterTime20 p n L k+lengthFactor p k*(k+1)+2*p.length+40

theorem dest_target_count_execution20 {n : Nat} (p : Program) (code : ServesCode20 p) (hdest : lookup p 9322=some dest3Body20)
    (ha : lookup p 9323=some destTargetBody20) (hf : lookup p 9324=some destTargetFilterBody20)
    (hlength : lookup p 287=some lengthBody)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (v : Fin n) (c : Color) (targets : List (Fin n)) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,.nat c.val,listVal (targets.map fun u => .nat u.val),.nat n]
      destTargetCountBody20 (.nat (destTargetCount20 G s v c targets)) (destTargetCountTime20 p n s.length targets.length) := by
  let env := [edgesVal G,stateVal s,.nat v.val,.nat c.val,listVal (targets.map fun u => .nat u.val),.nat n]
  let found := targets.filter (fun u => decide (Dest3 G s v u))
  obtain ⟨tf,ef,hF⟩ := dest_target_filter_execution20 p code hdest ha hf G s hs he v c targets
  have args : Evals p env [.var 4,exprList [.var 0,.var 1,.var 2,.var 3,.var 5]]
      [listVal (targets.map fun u => .nat u.val),targetContext20 G s v c] 30 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil env)))))) (Evals.nil env))
  have callF := Eval.call args hf ef
  let env1 := listVal (found.map fun u => Value.nat u.val)::env
  have lengthRun := length_body_execution p hlength (found.map fun u => Value.nat u.val)
  have callL : Eval p env1 (.call 287 [.var 0]) (.nat found.length) (3+lengthTime p (found.map fun u => Value.nat u.val).length+p.length+1) := by
    have raw := Eval.call (Evals.cons (Eval.var (show env1[0]?=some (listVal (found.map fun u => Value.nat u.val)) from rfl)) (Evals.nil env1)) hlength lengthRun
    simpa only [List.length_map] using raw
  have len : found.length≤targets.length := List.length_filter_le _ _
  have paidLength : lengthTime p (found.map fun u => Value.nat u.val).length≤lengthFactor p targets.length*(targets.length+1) := by
    apply (lengthTime_bound p _).trans
    simp only [List.length_map]
    unfold lengthFactor Arithmetic.scalarCeiling
    gcongr
  refine ⟨(30+tf+p.length+1)+(3+lengthTime p (found.map fun u => Value.nat u.val).length+p.length+1)+1,?_,?_⟩
  · simpa only [destTargetCountBody20,destTargetCount20,found] using Eval.letE callF callL
  · unfold destTargetCountTime20
    omega

def dest3CountBody20 : Expr := .letE (.call 101 [.var 3])
  (.call 9325 [.var 1,.var 2,.var 3,.lit 0,.var 0,.var 4])

def dest3CountTime20 (p : Program) (n L : Nat) : Nat := Arithmetic.rangeTime p n+destTargetCountTime20 p n L n+2*p.length+40

def dest3Entries20 : Program :=
  [(9322,dest3Body20),(9323,destTargetBody20),(9324,destTargetFilterBody20),(9325,destTargetCountBody20),(9328,dest3CountBody20)]

def dest3Program20 : Program := b3Program20++dest3Entries20

theorem dest3_count_execution20 {n : Nat} (p : Program) (code : ServesCode20 p)
    (hdest : lookup p 9322=some dest3Body20) (ha : lookup p 9323=some destTargetBody20)
    (hf : lookup p 9324=some destTargetFilterBody20) (hlength : lookup p 287=some lengthBody)
    (hc : lookup p 9325=some destTargetCountBody20)
    (G : EGraph n) (s : State n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) :
    BoundedRun p [edgesVal G,stateVal s,.nat v.val,.nat n] dest3CountBody20
      (.nat (dest3Count G s v)) (dest3CountTime20 p n s.length) := by
  let env := [edgesVal G,stateVal s,.nat v.val,.nat n]
  let vs := List.finRange n
  let env1 := listVal (vs.map fun u => Value.nat u.val)::env
  have range := Arithmetic.range_body_execution p code.h100 code.h101 n
  have rangeCall : Eval p env (.call 101 [.var 3]) (listVal (vs.map fun u => Value.nat u.val)) (6+Arithmetic.rangeTime p n+p.length+1) := by
    have raw := Eval.call (Evals.cons (Eval.var (show env[3]?=some (.nat n) from rfl)) (Evals.nil env)) code.h101 range
    simpa only [vs,←List.map_coe_finRange n,List.map_map,Function.comp_def] using raw
  obtain ⟨tf,ef,hF⟩ := dest_target_count_execution20 p code hdest ha hf hlength G s hs he v 0 vs
  have args : Evals p env1 [.var 1,.var 2,.var 3,.lit 0,.var 0,.var 4]
      [edgesVal G,stateVal s,.nat v.val,.nat (0:Color).val,listVal (vs.map fun u => .nat u.val),.nat n] (Nat.size 0+23) := by
    have raw := Evals.cons (Eval.var (p:=p) (show env1[1]?=some (edgesVal G) from rfl))
      (Evals.cons (Eval.var (show env1[2]?=some (stateVal s) from rfl))
        (Evals.cons (Eval.var (show env1[3]?=some (.nat v.val) from rfl))
          (Evals.cons (Eval.lit env1 0) (Evals.cons (Eval.var (show env1[0]?=some (listVal (vs.map fun u => Value.nat u.val)) from rfl))
            (Evals.cons (Eval.var (show env1[4]?=some (.nat n) from rfl)) (Evals.nil env1))))))
    convert raw using 1 <;> omega
  have countCall := Eval.call args hc ef
  refine ⟨(6+Arithmetic.rangeTime p n+p.length+1)+(Nat.size 0+23+tf+p.length+1)+1,?_,?_⟩
  · simpa only [dest3CountBody20,destTargetCount20,dest3Count,List.countP_eq_length_filter,vs] using Eval.letE rangeCall countCall
  · simp only [vs,List.length_finRange] at hF
    unfold dest3CountTime20
    simp only [Nat.size_zero]
    omega

theorem dest3_count_time_le_hits20 (p : Program) (n L : Nat) : dest3CountTime20 p n L≤3*hits3Time20 p n L := by
  unfold dest3CountTime20 destTargetCountTime20 destTargetFilterTime20 dest3Time20 hits3Time20 hitTargetCountTime20 hitTargetFilterTime20 loopFactor
  ring_nf
  omega

theorem dest3_count_time_polynomial20 (p : Program) (n L : Nat) (hL : L≤3*n) :
    dest3CountTime20 p n L≤10000000000000000000*(p.length+1)*(n+5)^12 := by
  have count := hits3_time_polynomial20 p n L hL
  have paid := (dest3_count_time_le_hits20 p n L).trans (Nat.mul_le_mul_left 3 count)
  nlinarith

theorem dest3_code20 : ServesCode20 dest3Program20 := by constructor <;> rfl

theorem dest3_count_closed_eval20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (v : Fin n) :
    BoundedRun dest3Program20 [edgesVal G,stateVal s,.nat v.val,.nat n] dest3CountBody20
      (.nat (dest3Count G s v)) (dest3CountTime20 dest3Program20 n s.length) :=
  dest3_count_execution20 dest3Program20 dest3_code20 rfl rfl rfl rfl rfl G s hs he v

end SmallDiameterColoring.D3C65.Ordinary20
