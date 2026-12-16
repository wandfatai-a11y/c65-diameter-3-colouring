import SmallDiameterColoring.SATReductionPrograms15
import SmallDiameterColoring.CandidatesProgram15
import SmallDiameterColoring.B1Selection15

namespace SmallDiameterColoring.SIM14.SAT

open Arithmetic Propagation Family15

set_option maxHeartbeats 4000000

def leafTrialBody15 : Expr :=
  .letE (.call 263 [.var 0,.var 1])
    (.call 182 [.fst (.var 2),.var 0,.fst (.snd (.snd (.snd (.var 2))))])

def leafFindBody15 : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.letE (.call 188 [.fst (.var 0),.var 1])
      (.ite (.isnil (.var 0)) (.call 189 [.snd (.var 1),.var 2]) (.var 0)))

def ternaryAdapterBody15 : Expr := .call 20 [.var 1,.var 0]
def ternaryFilterBody15 : Expr := filterLoopBody 192 191
def ternaryVerticesBody15 : Expr := .letE (.call 101 [.var 1]) (.call 192 [.var 0,.var 1])

def leafContextExpr15 : Expr := exprList [.var 2,.var 3,.var 1,.var 4]

def leafBody15 : Expr :=
  .letE (.call 193 [.var 1,.var 2])
    (.letE (.call 251 [.var 0])
      (.letE leafContextExpr15 (.call 189 [.var 1,.var 0])))

structure LeafCode15 (p : Program) : Prop where
  reduction : ReductionCode15 p
  family : FamilyCode p
  ternary : lookup p 20=some ternaryBody15
  trial : lookup p 188=some leafTrialBody15
  find : lookup p 189=some leafFindBody15
  leaf : lookup p 190=some leafBody15
  ternaryAdapter : lookup p 191=some ternaryAdapterBody15
  ternaryFilter : lookup p 192=some ternaryFilterBody15
  ternaryVertices : lookup p 193=some ternaryVerticesBody15

def leafContext15 {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n)) : Value :=
  listVal [edgesVal g,stateVal s,listVal (vertices.map fun v => .nat v.val),.nat n]

def leafTrialFactor15 (p : Program) (n : Nat) :=
  childAdapterFactor p n n n+terminalFactor15 p n+2*p.length+50

theorem leafTrial_source_execution15 (p : Program) (code : LeafCode15 p) {n : Nat}
    (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n)) (hv : vertices.length≤n)
    (a : Sampling.ColoringData n) (ha : a.GuessOnly) (hd : a.depth≤n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [guessVal a,leafContext15 g s vertices] leafTrialBody15
      (terminalOptionVal15 (Sampling.leafTrialFirstOrderC g s vertices a).1)
      (leafTrialFactor15 p n*((Sampling.leafTrialFirstOrderC g s vertices a).2+1)^2) := by
  let child := Sampling.pinChildC g s vertices a.query
  let answer := Sampling.terminalFirstOrderC g child.1
  let K := leafTrialFactor15 p n
  obtain ⟨tp,htp,hbp⟩ := child_adapter_execution p code.family g s vertices a ha hs he
  have hlen : child.1.length≤3*n := (Sampling.leafTrialC_length g s vertices a.query).trans hs
  obtain ⟨tt,htt,hbt⟩ := terminal_source_execution15 p code.reduction g child.1 hlen
  have hpa : Evals p [guessVal a,leafContext15 g s vertices] [.var 0,.var 1]
      [guessVal a,leafContext15 g s vertices] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hpc := Eval.call hpa code.family.h263 htp
  have hta : Evals p [stateVal child.1,guessVal a,leafContext15 g s vertices]
      [.fst (.var 2),.var 0,.fst (.snd (.snd (.snd (.var 2))))]
      [edgesVal g,stateVal child.1,.nat n] 16 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.nil _)))
  have htc := Eval.call hta code.reduction.terminal htt
  have h := Eval.letE hpc htc
  refine ⟨tp+tt+2*p.length+25,?_,?_⟩
  · convert h using 1 <;> (try simp only [leafTrialBody15,Sampling.leafTrialFirstOrderC,leafContext15,child,answer]) <;> ring
  · have hmono : childAdapterFactor p n vertices.length a.depth≤childAdapterFactor p n n n := by
      unfold childAdapterFactor pinChildBudget pinUnit
      gcongr
    have hPF : childAdapterFactor p n n n≤K := by dsimp [K,leafTrialFactor15]; omega
    have hTF : terminalFactor15 p n≤K := by dsimp [K,leafTrialFactor15]; omega
    have hpK : tp≤K*(child.2+1)^2 := hbp.trans
      (Nat.mul_le_mul (hmono.trans hPF) (by nlinarith : child.2≤(child.2+1)^2))
    have htK : tt≤K*(answer.2+1)^2 := hbt.trans (Nat.mul_le_mul_right _ hTF)
    have hdir : 2*p.length+25≤K := by dsimp [K,leafTrialFactor15]; omega
    have hsum : (child.2+1)^2+(answer.2+1)^2+1≤(child.2+answer.2+2)^2 := by ring_nf; omega
    have hh : tp+tt+2*p.length+25≤K*((child.2+1)^2+(answer.2+1)^2+1) :=
      by nlinarith only [hpK,htK,hdir]
    exact hh.trans (Nat.mul_le_mul_left K hsum)

def leafFindFactor15 (p : Program) (n : Nat) := leafTrialFactor15 p n+2*p.length+50

theorem leafFind_source_execution15 (p : Program) (code : LeafCode15 p) {n : Nat}
    (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n)) (hv : vertices.length≤n)
    (guesses : List (Sampling.ColoringData n))
    (hg : ∀a∈guesses, a.GuessOnly ∧ a.depth≤n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [guessesVal guesses,leafContext15 g s vertices] leafFindBody15
      (terminalOptionVal15 (Costed.findSomeM (Sampling.leafTrialFirstOrderC g s vertices) guesses).1)
      (leafFindFactor15 p n*((Costed.findSomeM (Sampling.leafTrialFirstOrderC g s vertices) guesses).2+1)^2) := by
  let ctx := leafContext15 g s vertices
  let K := leafFindFactor15 p n
  induction guesses with
  | nil =>
    have hc : Eval p [guessesVal (n := n) [],ctx] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call 188 [.fst (.var 0),.var 1])
      (.ite (.isnil (.var 0)) (.call 189 [.snd (.var 1),.var 2]) (.var 0))) (by decide : (1:Nat)≠0) hc (Eval.nil _)
    refine ⟨5,?_,?_⟩
    · simpa [leafFindBody15,Costed.findSomeM,terminalOptionVal15,ctx] using h
    ·
      simp only [Costed.findSomeM]
      dsimp [K,leafFindFactor15]
      omega
  | cons a guesses ih =>
    obtain ⟨tp,htp,hbp⟩ := leafTrial_source_execution15 p code g s vertices hv a (hg a (by simp)).1 (hg a (by simp)).2 hs he
    have hpa : Evals p [guessesVal (a::guesses),ctx] [.fst (.var 0),.var 1] [guessVal a,ctx] 7 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hpc := Eval.call hpa code.trial htp
    have hc : Eval p [guessesVal (a::guesses),ctx] (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    let trial := Sampling.leafTrialFirstOrderC g s vertices a
    have hPF : leafTrialFactor15 p n≤K := by dsimp [K,leafFindFactor15]; omega
    have hpK : tp≤K*(trial.2+1)^2 := hbp.trans (Nat.mul_le_mul_right _ hPF)
    cases ha : trial.1 with
    | some answer =>
      have ha' : (Sampling.leafTrialFirstOrderC g s vertices a).1=some answer := ha
      rw [ha] at hpc
      have hi : Eval p [terminalOptionVal15 (some answer),guessesVal (a::guesses),ctx] (.isnil (.var 0)) (.nat 0) 2 :=
        Eval.isnil_pair (Eval.var rfl)
      have hfinish := Eval.ite_zero (yes := .call 189 [.snd (.var 1),.var 2]) hi (Eval.var (p := p) (env := [terminalOptionVal15 (some answer),guessesVal (a::guesses),ctx]) (i := 0) rfl)
      have h := Eval.ite_zero (yes := .nil) hc (Eval.letE hpc hfinish)
      refine ⟨tp+p.length+16,?_,?_⟩
      · convert h using 1 <;> (try simp only [leafFindBody15,Costed.findSomeM,ha',terminalOptionVal15,ctx,Nat.size_one]) <;> ring
      · simp only [Costed.findSomeM,ha']
        change tp+p.length+16≤K*(trial.2+3)^2
        have hdir : p.length+16≤K := by dsimp [K,leafFindFactor15]; omega
        have hsum : (trial.2+1)^2+1≤(trial.2+3)^2 := by ring_nf; omega
        have hh : tp+p.length+16≤K*((trial.2+1)^2+1) := by nlinarith only [hpK,hdir]
        exact hh.trans (Nat.mul_le_mul_left K hsum)
    | none =>
      have ha' : (Sampling.leafTrialFirstOrderC g s vertices a).1=none := ha
      obtain ⟨tr,htr,hbr⟩ := ih (by intro b hb; exact hg b (by simp [hb]))
      let tail := Costed.findSomeM (Sampling.leafTrialFirstOrderC g s vertices) guesses
      rw [ha] at hpc
      have hra : Evals p [.nil,guessesVal (a::guesses),ctx] [.snd (.var 1),.var 2] [guessesVal guesses,ctx] 9 :=
        Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
      have hrc := Eval.call hra code.find htr
      have hi : Eval p [.nil,guessesVal (a::guesses),ctx] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
      have hfinish := Eval.ite_pos (no := .var 0) (by decide : (1:Nat)≠0) hi hrc
      have h := Eval.ite_zero (yes := .nil) hc (Eval.letE hpc hfinish)
      refine ⟨tp+tr+2*p.length+26,?_,?_⟩
      · convert h using 1 <;> (try simp only [leafFindBody15,Costed.findSomeM,ha',terminalOptionVal15,ctx,Nat.size_one]) <;> ring
      · simp only [Costed.findSomeM,ha']
        change tp+tr+2*p.length+26≤K*(trial.2+tail.2+3)^2
        have hdir : 2*p.length+26≤K := by dsimp [K,leafFindFactor15]; omega
        have hsum : (trial.2+1)^2+(tail.2+1)^2+1≤(trial.2+tail.2+3)^2 := by ring_nf; omega
        have hh : tp+tr+2*p.length+26≤K*((trial.2+1)^2+(tail.2+1)^2+1) := by nlinarith only [hpK,hbr,hdir]
        exact hh.trans (Nat.mul_le_mul_left K hsum)

def ternaryAdapterFactor15 (p : Program) (n : Nat) := ternaryTime15 p n+p.length+10

theorem ternaryAdapter_execution15 (p : Program) (code : LeafCode15 p) {n : Nat}
    (s : Exec.State n) (hs : s.length≤3*n) (v : Fin n) :
    BoundedRun p [.nat v.val,stateVal s] ternaryAdapterBody15 (boolVal (Exec.ternaryC s v).1)
      (ternaryAdapterFactor15 p n*(Exec.ternaryC s v).2) := by
  obtain ⟨t,ht,hb⟩ := ternary_body_execution15 p code.family.h0 code.family.h14 s hs v
  have ha : Evals p [.nat v.val,stateVal s] [.var 1,.var 0] [stateVal s,.nat v.val] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have h := Eval.call ha code.ternary ht
  refine ⟨_,h,?_⟩
  have hp : 1≤(Exec.ternaryC s v).2 := by dsimp only [Exec.ternaryC]; omega
  unfold ternaryAdapterFactor15
  nlinarith

def ternaryVerticesFactor15 (p : Program) (n : Nat) := rangeTime p n+loopFactor p (ternaryAdapterFactor15 p n)+2*p.length+20

theorem ternaryVertices_execution15 (p : Program) (code : LeafCode15 p) {n : Nat}
    (s : Exec.State n) (hs : s.length≤3*n) :
    BoundedRun p [stateVal s,.nat n] ternaryVerticesBody15
      (listVal ((Sampling.ternaryVerticesC s).1.map fun v => .nat v.val))
      (ternaryVerticesFactor15 p n*(Sampling.ternaryVerticesC s).2) := by
  let vs := List.finRange n
  have hf := filter_loop_execution p 192 191 ternaryAdapterBody15 code.ternaryFilter code.ternaryAdapter
    (fun v : Fin n => Value.nat v.val) (Exec.ternaryC s) vs (stateVal s) (ternaryAdapterFactor15 p n)
    (by intro v hv; exact ternaryAdapter_execution15 p code s hs v)
  obtain ⟨tf,htf,hbf⟩ := hf
  have hr := range_body_execution p code.family.h100 code.family.h101 n
  have hmap : vs.map (fun v => Value.nat v.val)=(List.range n).map Value.nat := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Value.nat) (List.map_coe_finRange n)
  rw [←hmap] at hr
  have hra : Evals p [stateVal s,.nat n] [.var 1] [.nat n] 4 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have hrc := Eval.call hra code.family.h101 hr
  have hfa : Evals p [listVal (vs.map fun v => .nat v.val),stateVal s,.nat n] [.var 0,.var 1]
      [listVal (vs.map fun v => .nat v.val),stateVal s] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hfc := Eval.call hfa code.ternaryFilter htf
  have h := Eval.letE hrc hfc
  refine ⟨rangeTime p n+tf+2*p.length+13,?_,?_⟩
  · convert h using 1 <;> (try simp only [ternaryVerticesBody15,Sampling.ternaryVerticesC,(Exec.ofFnC_spec _).1,vs,List.finRange]) <;> first | rfl | ring
  · have hF : loopFactor p (ternaryAdapterFactor15 p n)≤ternaryVerticesFactor15 p n := by unfold ternaryVerticesFactor15; omega
    have ht := hbf.trans (Nat.mul_le_mul_right (Costed.filterM (Exec.ternaryC s) vs).2 hF)
    have hd : rangeTime p n+2*p.length+13≤ternaryVerticesFactor15 p n := by unfold ternaryVerticesFactor15; omega
    simp only [Sampling.ternaryVerticesC,(Exec.ofFnC_spec _).1,(Exec.ofFnC_spec _).2]
    change rangeTime p n+tf+2*p.length+13≤ternaryVerticesFactor15 p n*((n+1)+(Costed.filterM (Exec.ternaryC s) vs).2+1)
    nlinarith

theorem ternaryVertices_length15 {n : Nat} (s : Exec.State n) : (Sampling.ternaryVerticesC s).1.length≤n := by
  rw [Sampling.ternaryVerticesC_value]
  unfold Sampling.ternaryVertices
  exact (List.length_filter_le _ _).trans (by simp)

def leafFactor15 (p : Program) (n : Nat) :=
  ternaryVerticesFactor15 p n+(n+1)*(10*p.length+200)+leafFindFactor15 p n+5*p.length+100

theorem leaf_source_execution15 (p : Program) (code : LeafCode15 p) {n : Nat}
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [edgesVal g,stateVal s,.nat n] leafBody15
      (terminalOptionVal15 (Sampling.leafFirstOrderC g s).1)
      (leafFactor15 p n*((Sampling.leafFirstOrderC g s).2+1)^2) := by
  let vertices := Sampling.ternaryVerticesC s
  let guesses := Sampling.coloringsDataC vertices.1
  let found := Costed.findSomeM (Sampling.leafTrialFirstOrderC g s vertices.1) guesses.1
  let K := leafFactor15 p n
  have hv : vertices.1.length≤n := ternaryVertices_length15 s
  obtain ⟨tv,htv,hbv⟩ := ternaryVertices_execution15 p code s hs
  obtain ⟨tg,htg,hbg⟩ := colorings_operational_overhead p code.family.h100 code.family.h251 code.family.h252 code.family.h253 vertices.1
  have hg : ∀a∈guesses.1, a.GuessOnly ∧ a.depth≤n := by
    intro a ha
    obtain ⟨h1,h2⟩ := Sampling.coloringsDataC_depth vertices.1 a ha
    exact ⟨h1,h2.trans_le hv⟩
  obtain ⟨tf,htf,hbf⟩ := leafFind_source_execution15 p code g s vertices.1 hv guesses.1 hg hs he
  have hva : Evals p [edgesVal g,stateVal s,.nat n] [.var 1,.var 2] [stateVal s,.nat n] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hvc := Eval.call hva code.ternaryVertices htv
  have hga : Evals p [listVal (vertices.1.map fun v => .nat v.val),edgesVal g,stateVal s,.nat n]
      [.var 0] [listVal (vertices.1.map fun v => .nat v.val)] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have hgc := Eval.call hga code.family.h251 htg
  have hctx : Eval p [guessesVal guesses.1,listVal (vertices.1.map fun v => .nat v.val),edgesVal g,stateVal s,.nat n]
      leafContextExpr15 (leafContext15 g s vertices.1) 19 :=
    Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil _))))
  have hfa : Evals p [leafContext15 g s vertices.1,guessesVal guesses.1,listVal (vertices.1.map fun v => .nat v.val),edgesVal g,stateVal s,.nat n]
      [.var 1,.var 0] [guessesVal guesses.1,leafContext15 g s vertices.1] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hfc := Eval.call hfa code.find htf
  have h := Eval.letE hvc (Eval.letE hgc (Eval.letE hctx hfc))
  refine ⟨tv+tg+tf+3*p.length+42,?_,?_⟩
  · convert h using 1 <;> (try simp only [leafBody15,leafContextExpr15,Sampling.leafFirstOrderC,vertices,guesses,found]) <;> ring
  · have hvF : ternaryVerticesFactor15 p n≤K := by dsimp [K,leafFactor15]; omega
    have hgF : (n+1)*(10*p.length+200)≤K := by dsimp [K,leafFactor15]; omega
    have hfF : leafFindFactor15 p n≤K := by dsimp [K,leafFactor15]; omega
    have hvK : tv≤K*(vertices.2+1)^2 := hbv.trans (Nat.mul_le_mul hvF (by nlinarith : vertices.2≤(vertices.2+1)^2))
    have hgCoeff : (vertices.1.length+1)*(10*p.length+200)≤K :=
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hv 1)).trans hgF
    have hgK : tg≤K*(guesses.2+1)^2 := hbg.trans (Nat.mul_le_mul hgCoeff (by nlinarith : guesses.2≤(guesses.2+1)^2))
    have hfK : tf≤K*(found.2+1)^2 := hbf.trans (Nat.mul_le_mul_right _ hfF)
    have hdir : 3*p.length+42≤K := by dsimp [K,leafFactor15]; omega
    have hsum : (vertices.2+1)^2+(guesses.2+1)^2+(found.2+1)^2+1≤(vertices.2+guesses.2+found.2+3)^2 := by ring_nf; omega
    have hstep : tv+tg+tf+3*p.length+42≤K*((vertices.2+1)^2+(guesses.2+1)^2+(found.2+1)^2+1) :=
      by nlinarith only [hvK,hgK,hfK,hdir]
    exact hstep.trans (Nat.mul_le_mul_left K hsum)

theorem leafFactor_polynomial15 (p : Program) (n : Nat) :
    leafFactor15 p n≤1000000000000*(p.length+1)*(n+10)^14 := by
  have hr := rangeTime_bound p n
  simp only [scalarCeiling] at hr
  simp only [leafFactor15,ternaryVerticesFactor15,loopFactor,ternaryAdapterFactor15,
    ternaryTime15,muScanStep,leafFindFactor15,leafTrialFactor15,childAdapterFactor,
    pinChildBudget,pinUnit,Family15.queryFactor,assignedFactor,terminalFactor15,reduceFactor15,
    vertexFactor15,edgeFactor15,viewTime15,memFactor,eqBudget,scalarCeiling]
  ring_nf at hr ⊢
  omega

theorem leaf_polynomial_execution15 (p : Program) (code : LeafCode15 p) {n : Nat}
    (g : Exec.EGraph n) (s : Exec.State n) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [edgesVal g,stateVal s,.nat n] leafBody15
      (terminalOptionVal15 (Sampling.leafFirstOrderC g s).1)
      (1000000000000*(p.length+1)*(n+10)^14*((Sampling.leafFirstOrderC g s).2+1)^2) := by
  obtain ⟨t,ht,hb⟩ := leaf_source_execution15 p code g s hs he
  exact ⟨t,ht,hb.trans (Nat.mul_le_mul_right _ (leafFactor_polynomial15 p n))⟩

end SmallDiameterColoring.SIM14.SAT
