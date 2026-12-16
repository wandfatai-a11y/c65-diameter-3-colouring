import SmallDiameterColoring.SATPointer15
import SmallDiameterColoring.SATDomain15
import SmallDiameterColoring.CandidateLoops15
import SmallDiameterColoring.D2DataProgram13

namespace SmallDiameterColoring.SIM14.SAT

open Arithmetic Propagation Family15

def vertexClauseBody15 : Expr :=
  .letE (.call 174 [.var 1,.var 0])
    (.pair (.pair (.lit 0) (.ite (.isnil (.var 0)) (.lit 0) (.lit 1))) constantFalseExpr)

def edgeColorBody15 : Expr :=
  .letE (.call 175 [.fst (.var 1),.fst (.snd (.snd (.var 1))),.var 0])
    (.letE (.call 175 [.fst (.snd (.var 2)),.snd (.snd (.snd (.var 2))),.var 1])
      (.pair (.var 1) (.var 0)))

def edgeClausesBody15 : Expr :=
  .letE (.call 174 [.var 1,.fst (.var 0)])
    (.letE (.call 174 [.var 2,.snd (.var 1)])
      (.letE (.pair (.var 1) (.pair (.var 0) (.var 2)))
        (.letE (.call 177 [.lit 0,.var 0])
          (.letE (.call 177 [.lit 1,.var 1])
            (.letE (.call 177 [.lit 2,.var 2]) (.pair (.var 2) (.pair (.var 1) (.pair (.var 0) .nil))))))))

def vertexLoopBody15 : Expr := mapLoopBody 179 176
def edgeLoopBody15 : Expr := flatLoopBody 180 178

def reduceBody15 : Expr :=
  .letE (.call 101 [.var 2])
    (.letE (.call 179 [.var 0,.var 2])
      (.letE (.call 180 [.var 2,.var 3]) (.call 100 [.var 1,.var 0])))

def terminalBody15 : Expr :=
  .letE (.call 181 [.var 0,.var 1,.var 2])
    (.letE (.call 172 [.var 0,.var 3])
      (.ite (.isnil (.var 0)) .nil (.pair (.pair (.var 3) (.fst (.var 0))) .nil)))

def decodeBody15 : Expr :=
  .ite (.isnil (.var 0)) (.lit 0)
    (.ite (.isnil (.snd (.var 0))) (.fst (.var 0))
      (.ite (.var 1) (.fst (.snd (.var 0))) (.fst (.var 0))))

def lookupBody15 : Expr :=
  .letE (.call 174 [.fst (.var 0),.var 1])
    (.letE (.call 150 [.snd (.var 1),.var 2]) (.call 183 [.var 1,.var 0]))

def lookupMapBody15 : Expr := .call 184 [.var 1,.var 0]
def materializeScanBody15 : Expr := mapLoopBody 186 187
def materializeBody15 : Expr := .letE (.call 101 [.var 1]) (.call 186 [.var 0,.var 1])

structure ReductionCode15 (p : Program) : Prop where
  sat : SolverCode15 p
  memPair : lookup p 0=some memPairBody
  view : lookup p 174=some viewBody15
  avoid : lookup p 175=some avoidBody15
  vertex : lookup p 176=some vertexClauseBody15
  edgeColor : lookup p 177=some edgeColorBody15
  edge : lookup p 178=some edgeClausesBody15
  vertices : lookup p 179=some vertexLoopBody15
  edges : lookup p 180=some edgeLoopBody15
  reduce : lookup p 181=some reduceBody15
  terminal : lookup p 182=some terminalBody15
  decode : lookup p 183=some decodeBody15
  colorQuery : lookup p 184=some lookupBody15
  materialize : lookup p 185=some materializeBody15
  materializeScan : lookup p 186=some materializeScanBody15
  lookupMap : lookup p 187=some lookupMapBody15

def colorVal15 (c : Color) : Value := .nat c.val
def terminalVal15 {n : Nat} (a : TwoSAT.TerminalColorData n) : Value := .pair (stateVal a.state) (assignmentVal a.assignment)
def terminalOptionVal15 {n : Nat} : Option (TwoSAT.TerminalColorData n) → Value
  | none => .nil | some a => .pair (terminalVal15 a) .nil

def vertexFactor15 (p : Program) (n : Nat) := viewTime15 p n+p.length+20
def edgeFactor15 (p : Program) (n : Nat) := 2*viewTime15 p n+20*p.length+100000

theorem domain_nonempty_execution15 (p : Program) (d : TwoSAT.Domain) (v s : Value) :
    Eval p [domainVal d,v,s] (.ite (.isnil (.var 0)) (.lit 0) (.lit 1))
      (boolVal (TwoSAT.nonempty d)) 5 := by
  cases d with
  | empty =>
    have hc : Eval p [domainVal .empty,v,s] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    simpa [boolVal,TwoSAT.nonempty] using Eval.ite_pos (no := .lit 1) (by decide : (1:Nat)≠0) hc (Eval.lit _ 0)
  | single c =>
    have hc : Eval p [domainVal (.single c),v,s] (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    simpa [boolVal,TwoSAT.nonempty] using Eval.ite_zero (yes := .lit 0) hc (Eval.lit _ 1)
  | pair a b h =>
    have hc : Eval p [domainVal (.pair a b h),v,s] (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    simpa [boolVal,TwoSAT.nonempty] using Eval.ite_zero (yes := .lit 0) hc (Eval.lit _ 1)

theorem vertex_source_execution15 (p : Program) (code : ReductionCode15 p) {n : Nat}
    (s : Exec.State n) (hs : s.length≤3*n) (v : Fin n) :
    BoundedRun p [.nat v.val,stateVal s] vertexClauseBody15 (clauseVal (TwoSAT.vertexClauseC s v).1)
      (vertexFactor15 p n*(TwoSAT.vertexClauseC s v).2) := by
  obtain ⟨tv,htv,hbv⟩ := view_source_execution15 p code.memPair s hs v
  have hva : Evals p [.nat v.val,stateVal s] [.var 1,.var 0] [stateVal s,.nat v.val] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hvc := Eval.call hva code.view htv
  let d := (TwoSAT.viewC s v).1
  have hn := domain_nonempty_execution15 p d (.nat v.val) (stateVal s)
  have hf : Eval p [domainVal d,.nat v.val,stateVal s] constantFalseExpr
      (atomVal (TwoSAT.Atom.constant false : TwoSAT.Atom n)) 3 := by
    simpa [constantFalseExpr] using Eval.pair (Eval.lit (p := p) [domainVal d,.nat v.val,stateVal s] 0) (Eval.lit _ 0)
  have hconst := Eval.pair (Eval.lit (p := p) [domainVal d,.nat v.val,stateVal s] 0) hn
  have h := Eval.letE hvc (Eval.pair hconst hf)
  refine ⟨tv+p.length+19,?_,?_⟩
  · convert h using 1 <;> simp [vertexClauseBody15,TwoSAT.vertexClauseC,clauseVal,atomVal,d] <;> ring
  · have hp : 1≤(TwoSAT.vertexClauseC s v).2 := by
      change 1≤(TwoSAT.viewC s v).2+3
      omega
    unfold vertexFactor15
    nlinarith

def edgeContext15 {n : Nat} (s : Exec.State n) (edge : Fin n×Fin n) : Value :=
  .pair (domainVal (TwoSAT.viewC s edge.1).1) (.pair (domainVal (TwoSAT.viewC s edge.2).1) (pairVal (edge.1.val,edge.2.val)))

def edgeColorSource15 {n : Nat} (s : Exec.State n) (edge : Fin n×Fin n) (c : Color) : Costed.Run (TwoSAT.Clause n) :=
  let x := TwoSAT.avoidC (TwoSAT.viewC s edge.1).1 edge.1 c
  let y := TwoSAT.avoidC (TwoSAT.viewC s edge.2).1 edge.2 c
  ((x.1,y.1),x.2+y.2+1)

theorem edgeColor_source_execution15 (p : Program) (code : ReductionCode15 p) {n : Nat}
    (s : Exec.State n) (edge : Fin n×Fin n) (c : Color) :
    BoundedRun p [.nat c.val,edgeContext15 s edge] edgeColorBody15 (clauseVal (edgeColorSource15 s edge c).1)
      (20000+2*p.length+40) := by
  let a := (TwoSAT.viewC s edge.1).1
  let b := (TwoSAT.viewC s edge.2).1
  obtain ⟨ta,hta,hba⟩ := avoid_source_execution15 p a edge.1 c
  obtain ⟨tb,htb,hbb⟩ := avoid_source_execution15 p b edge.2 c
  have haa : Evals p [.nat c.val,edgeContext15 s edge]
      [.fst (.var 1),.fst (.snd (.snd (.var 1))),.var 0] [domainVal a,.nat edge.1.val,.nat c.val] 13 :=
    Evals.cons (Eval.fst (Eval.var rfl))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have hac := Eval.call haa code.avoid hta
  let x := (TwoSAT.avoidC a edge.1 c).1
  have hba' : Evals p [atomVal x,.nat c.val,edgeContext15 s edge]
      [.fst (.snd (.var 2)),.snd (.snd (.snd (.var 2))),.var 1] [domainVal b,.nat edge.2.val,.nat c.val] 17 :=
    Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have hbc := Eval.call hba' code.avoid htb
  let y := (TwoSAT.avoidC b edge.2 c).1
  have hp : Eval p [atomVal y,atomVal x,.nat c.val,edgeContext15 s edge] (.pair (.var 1) (.var 0))
      (clauseVal (x,y)) 4 := Eval.pair (Eval.var rfl) (Eval.var rfl)
  have h := Eval.letE hac (Eval.letE hbc hp)
  refine ⟨ta+tb+2*p.length+38,?_,?_⟩
  · convert h using 1 <;> simp [edgeColorBody15,edgeColorSource15,a,b,x,y] <;> ring
  · omega

theorem edge_values_three15 {n : Nat} (s : Exec.State n) (edge : Fin n×Fin n) :
    (TwoSAT.edgeClausesC s edge).1=[(edgeColorSource15 s edge 0).1,
      (edgeColorSource15 s edge 1).1,(edgeColorSource15 s edge 2).1] := by
  simp only [TwoSAT.edgeClausesC,(Exec.ofFnC_spec _).1]
  rfl

theorem edge_source_execution15 (p : Program) (code : ReductionCode15 p) {n : Nat}
    (s : Exec.State n) (hs : s.length≤3*n) (edge : Fin n×Fin n) :
    BoundedRun p [pairVal (edge.1.val,edge.2.val),stateVal s] edgeClausesBody15
      (formulaVal (TwoSAT.edgeClausesC s edge).1) (edgeFactor15 p n*(TwoSAT.edgeClausesC s edge).2) := by
  let a := (TwoSAT.viewC s edge.1).1
  let b := (TwoSAT.viewC s edge.2).1
  let ctx := edgeContext15 s edge
  let encEdge := pairVal (edge.1.val,edge.2.val)
  obtain ⟨ta,hta,hba⟩ := view_source_execution15 p code.memPair s hs edge.1
  obtain ⟨tb,htb,hbb⟩ := view_source_execution15 p code.memPair s hs edge.2
  have haa : Evals p [encEdge,stateVal s] [.var 1,.fst (.var 0)] [stateVal s,.nat edge.1.val] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.nil _))
  have hac := Eval.call haa code.view hta
  have hba' : Evals p [domainVal a,encEdge,stateVal s] [.var 2,.snd (.var 1)] [stateVal s,.nat edge.2.val] 9 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
  have hbc := Eval.call hba' code.view htb
  have hctx : Eval p [domainVal b,domainVal a,encEdge,stateVal s] (.pair (.var 1) (.pair (.var 0) (.var 2))) ctx 8 :=
    Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.var rfl))
  obtain ⟨t0,h0,hb0⟩ := edgeColor_source_execution15 p code s edge 0
  obtain ⟨t1,h1,hb1⟩ := edgeColor_source_execution15 p code s edge 1
  obtain ⟨t2,h2,hb2⟩ := edgeColor_source_execution15 p code s edge 2
  let cl0 := (edgeColorSource15 s edge 0).1
  let cl1 := (edgeColorSource15 s edge 1).1
  let cl2 := (edgeColorSource15 s edge 2).1
  have ha0 : Evals p [ctx,domainVal b,domainVal a,encEdge,stateVal s] [.lit 0,.var 0] [.nat 0,ctx] 5 := by
    simpa only [Nat.size_zero] using Evals.cons (Eval.lit (p := p) [ctx,domainVal b,domainVal a,encEdge,stateVal s] 0)
      (Evals.cons (Eval.var (p := p) (env := [ctx,domainVal b,domainVal a,encEdge,stateVal s]) (i := 0) rfl) (Evals.nil _))
  have hc0 := Eval.call ha0 code.edgeColor h0
  have ha1 : Evals p [clauseVal cl0,ctx,domainVal b,domainVal a,encEdge,stateVal s] [.lit 1,.var 1] [.nat 1,ctx] 7 := by
    simpa only [Nat.size_one] using Evals.cons (Eval.lit (p := p) [clauseVal cl0,ctx,domainVal b,domainVal a,encEdge,stateVal s] 1)
      (Evals.cons (Eval.var (p := p) (env := [clauseVal cl0,ctx,domainVal b,domainVal a,encEdge,stateVal s]) (i := 1) rfl) (Evals.nil _))
  have hc1 := Eval.call ha1 code.edgeColor h1
  have sizeTwo : (2:Nat).size=2 := by simpa using Nat.size_pow (n := 1)
  have ha2 : Evals p [clauseVal cl1,clauseVal cl0,ctx,domainVal b,domainVal a,encEdge,stateVal s]
      [.lit 2,.var 2] [.nat 2,ctx] 9 := by
    simpa only [sizeTwo] using Evals.cons (Eval.lit (p := p)
      [clauseVal cl1,clauseVal cl0,ctx,domainVal b,domainVal a,encEdge,stateVal s] 2)
      (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hc2 := Eval.call ha2 code.edgeColor h2
  have hout : Eval p [clauseVal cl2,clauseVal cl1,clauseVal cl0,ctx,domainVal b,domainVal a,encEdge,stateVal s]
      (.pair (.var 2) (.pair (.var 1) (.pair (.var 0) .nil))) (formulaVal [cl0,cl1,cl2]) 10 :=
    Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil _)))
  have h := Eval.letE hac (Eval.letE hbc (Eval.letE hctx (Eval.letE hc0 (Eval.letE hc1 (Eval.letE hc2 hout)))))
  refine ⟨ta+tb+t0+t1+t2+5*p.length+66,?_,?_⟩
  · convert h using 1 <;> (try simp only [edgeClausesBody15,edge_values_three15,cl0,cl1,cl2,ctx,a,b,encEdge]) <;> ring
  · have hp : 1≤(TwoSAT.edgeClausesC s edge).2 := by
      dsimp only [TwoSAT.edgeClausesC]
      omega
    unfold edgeFactor15
    nlinarith

def reduceFactor15 (p : Program) (n : Nat) :=
  rangeTime p n+loopFactor p (vertexFactor15 p n)+loopFactor p (edgeFactor15 p n)+5*p.length+100

theorem reduce_source_execution15 (p : Program) (code : ReductionCode15 p) {n : Nat}
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) :
    BoundedRun p [edgesVal g,stateVal s,.nat n] reduceBody15 (formulaVal (TwoSAT.reduceC g s).1)
      (reduceFactor15 p n*(TwoSAT.reduceC g s).2) := by
  let vs := List.finRange n
  let fvertex := TwoSAT.vertexClauseC s
  let fedge := TwoSAT.edgeClausesC s
  have hv := map_loop_execution p 179 176 vertexClauseBody15 code.vertices code.vertex
    (fun v : Fin n => Value.nat v.val) clauseVal fvertex vs (stateVal s) (vertexFactor15 p n)
    (by intro v hv; exact vertex_source_execution15 p code s hs v)
  have he := flat_loop_execution p 180 178 edgeClausesBody15 code.edges code.edge code.sat.append
    (fun e : Fin n×Fin n => pairVal (e.1.val,e.2.val)) clauseVal fedge g.edges (stateVal s) (edgeFactor15 p n)
    (by intro e he; exact edge_source_execution15 p code s hs e)
  obtain ⟨tv,htv,hbv⟩ := hv
  obtain ⟨te,hte,hbe⟩ := he
  have hre := range_body_execution p code.sat.append code.sat.range n
  have hmap : vs.map (fun v => Value.nat v.val)=(List.range n).map Value.nat := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Value.nat) (List.map_coe_finRange n)
  rw [←hmap] at hre
  have hra : Evals p [edgesVal g,stateVal s,.nat n] [.var 2] [.nat n] 5 :=
    Evals.cons (Eval.var rfl) (Evals.nil _)
  have hrc := Eval.call hra code.sat.range hre
  have hva : Evals p [listVal (vs.map (fun v => Value.nat v.val)),edgesVal g,stateVal s,.nat n]
      [.var 0,.var 2] [listVal (vs.map (fun v => Value.nat v.val)),stateVal s] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hvc := Eval.call hva code.vertices htv
  let vertices := (Costed.mapM fvertex vs).1
  let edges := (Costed.flatMapM fedge g.edges).1
  have hea : Evals p [formulaVal vertices,listVal (vs.map (fun v => Value.nat v.val)),edgesVal g,stateVal s,.nat n]
      [.var 2,.var 3] [edgesVal g,stateVal s] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hEdges : edgesVal g=listVal (g.edges.map (fun e => pairVal (e.1.val,e.2.val))) := by
    simp [edgesVal,pairsVal,indexPair,List.map_map,Function.comp_def]
  rw [←hEdges] at hte
  have hec := Eval.call hea code.edges hte
  have happ := append_body_execution p code.sat.append (vertices.map clauseVal) (edges.map clauseVal)
  have haa : Evals p [formulaVal edges,formulaVal vertices,listVal (vs.map (fun v => Value.nat v.val)),edgesVal g,stateVal s,.nat n]
      [.var 1,.var 0] [formulaVal vertices,formulaVal edges] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hac := Eval.call haa code.sat.append happ
  have h := Eval.letE hrc (Eval.letE hvc (Eval.letE hec hac))
  refine ⟨rangeTime p n+tv+te+appendTime p vertices.length+4*p.length+35,?_,?_⟩
  · convert h using 1 <;> simp only [reduceBody15,TwoSAT.reduceC,(Exec.ofFnC_spec _).1,
      (Exec.appendC_spec _ _).1,formulaVal,List.map_append,List.length_map,vertices,edges,vs,fvertex,fedge,List.finRange] <;> first | rfl | ring
  · have hvr : 1≤n+1 := by omega
    have happCost : appendTime p vertices.length≤(p.length+20)*(vertices.length+1) := by
      unfold appendTime
      nlinarith
    have hrange : rangeTime p n≤reduceFactor15 p n*(n+1) := by unfold reduceFactor15; nlinarith
    have hvF : loopFactor p (vertexFactor15 p n)≤reduceFactor15 p n := by unfold reduceFactor15; omega
    have heF : loopFactor p (edgeFactor15 p n)≤reduceFactor15 p n := by unfold reduceFactor15; omega
    have haF : p.length+20≤reduceFactor15 p n := by unfold reduceFactor15; omega
    have hdir : 4*p.length+35≤reduceFactor15 p n := by unfold reduceFactor15; omega
    have hvB := hbv.trans (Nat.mul_le_mul_right (Costed.mapM fvertex vs).2 hvF)
    have heB := hbe.trans (Nat.mul_le_mul_right (Costed.flatMapM fedge g.edges).2 heF)
    have haB := happCost.trans (Nat.mul_le_mul_right (vertices.length+1) haF)
    simp only [TwoSAT.reduceC,(Exec.ofFnC_spec _).1,(Exec.ofFnC_spec _).2,(Exec.appendC_spec _ _).2]
    change rangeTime p n+tv+te+appendTime p vertices.length+4*p.length+35≤
      reduceFactor15 p n*((n+1)+(Costed.mapM fvertex vs).2+(Costed.flatMapM fedge g.edges).2+vertices.length+1+3)
    nlinarith

def reduceUpper15 (p : Program) (n : Nat) :=
  (n+1)^2*(3*p.length+50+2*scalarCeiling n)+loopFactor p (vertexFactor15 p n)+
    loopFactor p (edgeFactor15 p n)+5*p.length+100

theorem reduceFactor_polynomial15 (p : Program) (n : Nat) :
    reduceFactor15 p n≤100000000*(p.length+1)*(n+10)^8 := by
  have hr := rangeTime_bound p n
  have h1 : reduceFactor15 p n≤reduceUpper15 p n := by
    unfold reduceFactor15 reduceUpper15
    omega
  apply h1.trans
  simp only [reduceUpper15,loopFactor,vertexFactor15,edgeFactor15,viewTime15,memFactor,eqBudget,scalarCeiling]
  ring_nf
  omega

def terminalFactor15 (p : Program) (n : Nat) :=
  reduceFactor15 p n+100000000*(p.length+1)*(n+10)^8+3*p.length+50

theorem terminalFactor_polynomial15 (p : Program) (n : Nat) :
    terminalFactor15 p n≤1000000000*(p.length+1)*(n+10)^8 := by
  have hr := reduceFactor_polynomial15 p n
  unfold terminalFactor15
  ring_nf at hr ⊢
  omega

theorem terminal_source_execution15 (p : Program) (code : ReductionCode15 p) {n : Nat}
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) :
    BoundedRun p [edgesVal g,stateVal s,.nat n] terminalBody15
      (terminalOptionVal15 (Sampling.terminalFirstOrderC g s).1)
      (terminalFactor15 p n*((Sampling.terminalFirstOrderC g s).2+1)^2) := by
  let reduced := TwoSAT.reduceC g s
  let solved := TwoSAT.solveFirstOrderC n reduced.1
  let K := terminalFactor15 p n
  obtain ⟨tr,htr,hbr⟩ := reduce_source_execution15 p code g s hs
  obtain ⟨ts,hts,hbs⟩ := solve_source_execution15 p code.sat n reduced.1
  have hra : Evals p [edgesVal g,stateVal s,.nat n] [.var 0,.var 1,.var 2]
      [edgesVal g,stateVal s,.nat n] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have hrc := Eval.call hra code.reduce htr
  have hsa : Evals p [formulaVal reduced.1,edgesVal g,stateVal s,.nat n] [.var 0,.var 3]
      [formulaVal reduced.1,.nat n] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hsc := Eval.call hsa code.sat.solve hts
  have hRF : reduceFactor15 p n≤K := by dsimp [K,terminalFactor15]; omega
  have hSF : 100000000*(p.length+1)*(n+10)^8≤K := by dsimp [K,terminalFactor15]; omega
  have hd : 2*p.length+34≤K := by dsimp [K,terminalFactor15]; omega
  have hrK : tr≤K*(reduced.2+1)^2 := hbr.trans (Nat.mul_le_mul hRF (by nlinarith : reduced.2≤(reduced.2+1)^2))
  have hsK : ts≤K*(solved.2+1)^2 := hbs.trans (Nat.mul_le_mul_right _ hSF)
  have hsum : (reduced.2+1)^2+(solved.2+1)^2+1≤(reduced.2+solved.2+4)^2 := by ring_nf; omega
  have hcost : tr+ts+2*p.length+34≤K*(reduced.2+solved.2+4)^2 := by
    apply le_trans (show tr+ts+2*p.length+34≤K*((reduced.2+1)^2+(solved.2+1)^2+1) by nlinarith only [hrK,hsK,hd])
    exact Nat.mul_le_mul_left K hsum
  cases ha : solved.1 with
  | none =>
    have ha' : (TwoSAT.solveFirstOrderC n reduced.1).1=none := ha
    rw [ha'] at hsc
    have hi : Eval p [.nil,formulaVal reduced.1,edgesVal g,stateVal s,.nat n] (.isnil (.var 0)) (.nat 1) 2 :=
      Eval.isnil_nil (Eval.var rfl)
    have hfinish := Eval.ite_pos (no := .pair (.pair (.var 3) (.fst (.var 0))) .nil)
      (by decide : (1:Nat)≠0) hi (Eval.nil _)
    have h := Eval.letE hrc (Eval.letE hsc hfinish)
    refine ⟨tr+ts+2*p.length+27,?_,?_⟩
    · convert h using 1 <;> simp [terminalBody15,Sampling.terminalFirstOrderC,ha',reduced,solved,terminalOptionVal15] <;> ring
    · change tr+ts+2*p.length+27≤K*(reduced.2+solved.2+4)^2
      exact (show tr+ts+2*p.length+27≤tr+ts+2*p.length+34 by omega).trans hcost
  | some a =>
    have ha' : (TwoSAT.solveFirstOrderC n reduced.1).1=some a := ha
    rw [ha'] at hsc
    let answer := assignmentOptionVal15 (some a)
    have hi : Eval p [answer,formulaVal reduced.1,edgesVal g,stateVal s,.nat n] (.isnil (.var 0)) (.nat 0) 2 :=
      Eval.isnil_pair (Eval.var rfl)
    have hout : Eval p [answer,formulaVal reduced.1,edgesVal g,stateVal s,.nat n]
        (.pair (.pair (.var 3) (.fst (.var 0))) .nil)
        (terminalOptionVal15 (some (TwoSAT.TerminalColorData.mk s a))) 9 :=
      Eval.pair (Eval.pair (Eval.var rfl) (Eval.fst (Eval.var rfl))) (Eval.nil _)
    have hfinish := Eval.ite_zero (yes := .nil) hi hout
    have h := Eval.letE hrc (Eval.letE hsc hfinish)
    refine ⟨tr+ts+2*p.length+34,?_,?_⟩
    · convert h using 1 <;> simp [terminalBody15,Sampling.terminalFirstOrderC,ha',reduced,solved,terminalOptionVal15,answer] <;> ring
    · change tr+ts+2*p.length+34≤K*(reduced.2+solved.2+4)^2
      exact hcost

theorem decode_source_execution15 (p : Program) (d : TwoSAT.Domain) (b : Bool) :
    BoundedRun p [domainVal d,boolVal b] decodeBody15 (colorVal15 (TwoSAT.decode d b)) 100 := by
  cases d with
  | empty =>
    have hc : Eval p [domainVal .empty,boolVal b] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .ite (.isnil (.snd (.var 0))) (.fst (.var 0))
      (.ite (.var 1) (.fst (.snd (.var 0))) (.fst (.var 0)))) (by decide : (1:Nat)≠0) hc (Eval.lit _ 0)
    exact ⟨5,by simpa [decodeBody15,TwoSAT.decode,colorVal15] using h,by decide⟩
  | single c =>
    have hc : Eval p [domainVal (.single c),boolVal b] (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have hs : Eval p [domainVal (.single c),boolVal b] (.isnil (.snd (.var 0))) (.nat 1) 3 :=
      Eval.isnil_nil (Eval.snd (Eval.var rfl))
    have hh : Eval p [domainVal (.single c),boolVal b] (.fst (.var 0)) (.nat c.val) 2 := Eval.fst (Eval.var rfl)
    have h := Eval.ite_zero (yes := .lit 0) hc
      (Eval.ite_pos (no := .ite (.var 1) (.fst (.snd (.var 0))) (.fst (.var 0))) (by decide : (1:Nat)≠0) hs hh)
    exact ⟨10,by simpa [decodeBody15,TwoSAT.decode,colorVal15] using h,by decide⟩
  | pair a c hd =>
    have hc : Eval p [domainVal (.pair a c hd),boolVal b] (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have hs : Eval p [domainVal (.pair a c hd),boolVal b] (.isnil (.snd (.var 0))) (.nat 0) 3 :=
      Eval.isnil_pair (Eval.snd (Eval.var rfl))
    cases b with
    | false =>
      have ht : Eval p [domainVal (.pair a c hd),boolVal false] (.var 1) (.nat 0) 2 := Eval.var rfl
      have hh : Eval p [domainVal (.pair a c hd),boolVal false] (.fst (.var 0)) (.nat a.val) 2 := Eval.fst (Eval.var rfl)
      have h := Eval.ite_zero (yes := .lit 0) hc (Eval.ite_zero (yes := .fst (.var 0)) hs
        (Eval.ite_zero (yes := .fst (.snd (.var 0))) ht hh))
      exact ⟨12,by simpa [decodeBody15,TwoSAT.decode,colorVal15] using h,by decide⟩
    | true =>
      have ht : Eval p [domainVal (.pair a c hd),boolVal true] (.var 1) (.nat 1) 2 := Eval.var rfl
      have hh : Eval p [domainVal (.pair a c hd),boolVal true] (.fst (.snd (.var 0))) (.nat c.val) 3 :=
        Eval.fst (Eval.snd (Eval.var rfl))
      have h := Eval.ite_zero (yes := .lit 0) hc (Eval.ite_zero (yes := .fst (.var 0)) hs
        (Eval.ite_pos (no := .fst (.var 0)) (by decide : (1:Nat)≠0) ht hh))
      exact ⟨14,by simpa [decodeBody15,TwoSAT.decode,colorVal15] using h,by decide⟩

def lookupFactor15 (p : Program) (n : Nat) :=
  viewTime15 p n+(n+1)*(p.length+20+2*scalarCeiling n)+3*p.length+200

theorem lookup_source_execution15 (p : Program) (code : ReductionCode15 p) {n : Nat}
    (answer : TwoSAT.TerminalColorData n) (hs : answer.state.length≤3*n) (v : Fin n) :
    BoundedRun p [terminalVal15 answer,.nat v.val] lookupBody15
      (colorVal15 (Sampling.terminalLookupDataC answer v).1)
      (lookupFactor15 p n*(Sampling.terminalLookupDataC answer v).2) := by
  let d := (TwoSAT.viewC answer.state v).1
  let b := (answer.assignment.queryDataC v).1
  obtain ⟨tv,htv,hbv⟩ := view_source_execution15 p code.memPair answer.state hs v
  have hva : Evals p [terminalVal15 answer,.nat v.val] [.fst (.var 0),.var 1] [stateVal answer.state,.nat v.val] 7 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hvc := Eval.call hva code.view htv
  have hq := query_body_execution p code.sat.query answer.assignment v
  have hqa : Evals p [domainVal d,terminalVal15 answer,.nat v.val] [.snd (.var 1),.var 2]
      [assignmentVal answer.assignment,.nat v.val] 9 :=
    Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hqc := Eval.call hqa code.sat.query hq
  obtain ⟨td,htd,hbd⟩ := decode_source_execution15 p d b
  have hda : Evals p [boolVal b,domainVal d,terminalVal15 answer,.nat v.val] [.var 1,.var 0]
      [domainVal d,boolVal b] 6 := Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hdc := Eval.call hda code.decode htd
  have h := Eval.letE hvc (Eval.letE hqc hdc)
  refine ⟨tv+queryTime p v.val+td+3*p.length+27,?_,?_⟩
  · convert h using 1 <;> simp [lookupBody15,Sampling.terminalLookupDataC,d,b] <;> ring
  · have hqt := queryTime_bound p v.val
    have hsc := scalarCeiling_mono v.val n (Nat.le_of_lt v.isLt)
    have hbound : queryTime p v.val≤(n+1)*(p.length+20+2*scalarCeiling n) :=
      hqt.trans (Nat.mul_le_mul (by have := v.isLt; omega) (by omega))
    have hpos : 1≤(Sampling.terminalLookupDataC answer v).2 := by
      change 1≤(TwoSAT.viewC answer.state v).2+(answer.assignment.queryDataC v).2+3
      omega
    unfold lookupFactor15
    nlinarith

theorem materialize_scan_exact15 {n : Nat} (answer : TwoSAT.TerminalColorData n) (vs : List (Fin n)) :
    Sampling.materializeScanDataC answer vs=Costed.mapM (Sampling.terminalLookupDataC answer) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Sampling.materializeScanDataC,Costed.mapM,ih]

def lookupMapFactor15 (p : Program) (n : Nat) := lookupFactor15 p n+p.length+10

theorem lookup_map_execution15 (p : Program) (code : ReductionCode15 p) {n : Nat}
    (answer : TwoSAT.TerminalColorData n) (hs : answer.state.length≤3*n) (v : Fin n) :
    BoundedRun p [.nat v.val,terminalVal15 answer] lookupMapBody15
      (colorVal15 (Sampling.terminalLookupDataC answer v).1)
      (lookupMapFactor15 p n*(Sampling.terminalLookupDataC answer v).2) := by
  obtain ⟨t,ht,hb⟩ := lookup_source_execution15 p code answer hs v
  have ha : Evals p [.nat v.val,terminalVal15 answer] [.var 1,.var 0] [terminalVal15 answer,.nat v.val] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have h := Eval.call ha code.colorQuery ht
  refine ⟨_,h,?_⟩
  have hp : 1≤(Sampling.terminalLookupDataC answer v).2 := by
    change 1≤(TwoSAT.viewC answer.state v).2+(answer.assignment.queryDataC v).2+3
    omega
  unfold lookupMapFactor15
  nlinarith

def materializeFactor15 (p : Program) (n : Nat) := rangeTime p n+loopFactor p (lookupMapFactor15 p n)+2*p.length+20

theorem materialize_source_execution15 (p : Program) (code : ReductionCode15 p) {n : Nat}
    (answer : TwoSAT.TerminalColorData n) (hs : answer.state.length≤3*n) :
    BoundedRun p [terminalVal15 answer,.nat n] materializeBody15
      (listVal ((Sampling.materializeDataC answer).1.map colorVal15))
      (materializeFactor15 p n*(Sampling.materializeDataC answer).2) := by
  let vs := List.finRange n
  have hloop := map_loop_execution p 186 187 lookupMapBody15 code.materializeScan code.lookupMap
    (fun v : Fin n => Value.nat v.val) colorVal15 (Sampling.terminalLookupDataC answer) vs (terminalVal15 answer)
    (lookupMapFactor15 p n) (by intro v hv; exact lookup_map_execution15 p code answer hs v)
  obtain ⟨tl,htl,hbl⟩ := hloop
  have hr := range_body_execution p code.sat.append code.sat.range n
  have hmap : vs.map (fun v => Value.nat v.val)=(List.range n).map Value.nat := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Value.nat) (List.map_coe_finRange n)
  rw [←hmap] at hr
  have hra : Evals p [terminalVal15 answer,.nat n] [.var 1] [.nat n] 4 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have hrc := Eval.call hra code.sat.range hr
  have hla : Evals p [listVal (vs.map (fun v => Value.nat v.val)),terminalVal15 answer,.nat n]
      [.var 0,.var 1] [listVal (vs.map (fun v => Value.nat v.val)),terminalVal15 answer] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hlc := Eval.call hla code.materializeScan htl
  have h := Eval.letE hrc hlc
  refine ⟨rangeTime p n+tl+2*p.length+13,?_,?_⟩
  · convert h using 1 <;> (try simp only [materializeBody15,Sampling.materializeDataC,materialize_scan_exact15,
      (Exec.ofFnC_spec _).1,vs,List.finRange]) <;> first | rfl | ring
  · have hLF : loopFactor p (lookupMapFactor15 p n)≤materializeFactor15 p n := by unfold materializeFactor15; omega
    have hL := hbl.trans (Nat.mul_le_mul_right (Costed.mapM (Sampling.terminalLookupDataC answer) vs).2 hLF)
    have hdir : rangeTime p n+2*p.length+13≤materializeFactor15 p n := by unfold materializeFactor15; omega
    simp only [Sampling.materializeDataC,materialize_scan_exact15,(Exec.ofFnC_spec _).1,(Exec.ofFnC_spec _).2]
    change rangeTime p n+tl+2*p.length+13≤materializeFactor15 p n*((n+1)+(Costed.mapM (Sampling.terminalLookupDataC answer) vs).2+1)
    nlinarith

theorem lookupFactor_polynomial15 (p : Program) (n : Nat) :
    lookupFactor15 p n≤100000000*(p.length+1)*(n+10)^8 := by
  simp only [lookupFactor15,viewTime15,memFactor,eqBudget,scalarCeiling]
  ring_nf
  omega

theorem materializeFactor_polynomial15 (p : Program) (n : Nat) :
    materializeFactor15 p n≤100000000*(p.length+1)*(n+10)^8 := by
  have hr := rangeTime_bound p n
  have hh : (n+1)^2*(3*p.length+50+2*scalarCeiling n)+
      loopFactor p (lookupMapFactor15 p n)+2*p.length+20≤100000000*(p.length+1)*(n+10)^8 := by
    simp only [loopFactor,lookupMapFactor15,lookupFactor15,viewTime15,memFactor,eqBudget,scalarCeiling]
    ring_nf
    omega
  apply le_trans (show materializeFactor15 p n≤(n+1)^2*(3*p.length+50+2*scalarCeiling n)+
      loopFactor p (lookupMapFactor15 p n)+2*p.length+20 by unfold materializeFactor15; omega)
  exact hh

theorem terminal_polynomial_execution15 (p : Program) (code : ReductionCode15 p) {n : Nat}
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) :
    BoundedRun p [edgesVal g,stateVal s,.nat n] terminalBody15
      (terminalOptionVal15 (Sampling.terminalFirstOrderC g s).1)
      (1000000000*(p.length+1)*(n+10)^8*((Sampling.terminalFirstOrderC g s).2+1)^2) := by
  obtain ⟨t,ht,hb⟩ := terminal_source_execution15 p code g s hs
  exact ⟨t,ht,hb.trans (Nat.mul_le_mul_right _ (terminalFactor_polynomial15 p n))⟩

def reductionProgram15 : Program := [(0,memPairBody)]++solverProgram15++[
  (174,viewBody15),(175,avoidBody15),(176,vertexClauseBody15),(177,edgeColorBody15),
  (178,edgeClausesBody15),(179,vertexLoopBody15),(180,edgeLoopBody15),(181,reduceBody15),
  (182,terminalBody15),(183,decodeBody15),(184,lookupBody15),(185,materializeBody15),
  (186,materializeScanBody15),(187,lookupMapBody15)]

theorem reduction_program_code15 : ReductionCode15 reductionProgram15 :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem closed_terminal_execution15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) :
    BoundedRun reductionProgram15 [edgesVal g,stateVal s,.nat n] terminalBody15
      (terminalOptionVal15 (Sampling.terminalFirstOrderC g s).1)
      (1000000000*(reductionProgram15.length+1)*(n+10)^8*((Sampling.terminalFirstOrderC g s).2+1)^2) :=
  terminal_polynomial_execution15 reductionProgram15 reduction_program_code15 g s hs

theorem closed_materialize_execution15 {n : Nat} (answer : TwoSAT.TerminalColorData n) (hs : answer.state.length≤3*n) :
    BoundedRun reductionProgram15 [terminalVal15 answer,.nat n] materializeBody15
      (listVal ((Sampling.materializeDataC answer).1.map colorVal15))
      (100000000*(reductionProgram15.length+1)*(n+10)^8*(Sampling.materializeDataC answer).2) := by
  obtain ⟨t,ht,hb⟩ := materialize_source_execution15 reductionProgram15 reduction_program_code15 answer hs
  exact ⟨t,ht,hb.trans (Nat.mul_le_mul_right _ (materializeFactor_polynomial15 reductionProgram15 n))⟩

end SmallDiameterColoring.SIM14.SAT
