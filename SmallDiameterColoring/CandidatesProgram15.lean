import SmallDiameterColoring.CandidateLoops15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

def exprList (xs : List Expr) : Expr := xs.foldr Expr.pair .nil
def contextField : Nat → Expr
  | 0 => .fst (.var 1)
  | k+1 => .fst ((List.replicate (k+1) ()).foldl (fun e _ => .snd e) (.var 1))

def childAdapterBody : Expr := .call 256 [contextField 0,contextField 1,contextField 2,.var 0,contextField 3]
def seedMapBody : Expr := mapLoopBody 259 263
def seedBody : Expr :=
  .letE (.call 251 [.var 2]) (.call 259 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4]])
def seedAdapterBody : Expr := .call 258 [contextField 0,contextField 1,.var 0,contextField 2]
def rawBody : Expr := flatLoopBody 260 264
def progressAdapterBody : Expr := .call 257 [contextField 0,.var 0,contextField 1]
def keepBody : Expr := filterLoopBody 261 265
def candidatesBody : Expr :=
  .letE (.call 260 [.var 2,exprList [.var 0,.var 1,.var 3]])
    (.call 261 [.var 0,exprList [.var 2,.var 4]])

-- Finite, explicit availability of the actual procedure bodies. This record
-- contains only lookup equalities, never an assumed execution or free callback.
structure FamilyCode (p : Program) : Prop where
  h0 : lookup p 0=some memPairBody
  h1 : lookup p 1=some eligibleBody
  h2 : lookup p 2=some findBody
  h3 : lookup p 3=some eraseBody
  h4 : lookup p 4=some movesBody
  h5 : lookup p 5=some saturateBody
  h7 : lookup p 7=some moveTargetsBody
  h8 : lookup p 8=some moveColorsBody
  h9 : lookup p 9=some moveOriginsBody
  h10 : lookup p 10=some emptyAtBody
  h11 : lookup p 11=some emptyScanBody
  h12 : lookup p 12=some rejectBody
  h14 : lookup p 14=some muScanBody
  h15 : lookup p 15=some muBody
  h16 : lookup p 16=some assignedBody
  h100 : lookup p 100=some appendBody
  h101 : lookup p 101=some rangeBody
  h250 : lookup p 250=some queryBody
  h251 : lookup p 251=some coloringsBody
  h252 : lookup p 252=some expandBody
  h253 : lookup p 253=some expandAllBody
  h255 : lookup p 255=some pinBody
  h256 : lookup p 256=some pinChildBody
  h257 : lookup p 257=some progressBody
  h258 : lookup p 258=some seedBody
  h259 : lookup p 259=some seedMapBody
  h260 : lookup p 260=some rawBody
  h261 : lookup p 261=some keepBody
  h262 : lookup p 262=some candidatesBody
  h263 : lookup p 263=some childAdapterBody
  h264 : lookup p 264=some seedAdapterBody
  h265 : lookup p 265=some progressAdapterBody

def familyVal {n : Nat} (family : List (List (Fin n))) : Value :=
  listVal (family.map fun vs => listVal (vs.map fun v => .nat v.val))
def statesVal {n : Nat} (states : List (Exec.State n)) : Value := listVal (states.map stateVal)

def childAdapterFactor (p : Program) (n k d : Nat) := pinChildBudget p n k d+p.length+26
def seedFactor (p : Program) (n k : Nat) :=
  (k+1)*(10*p.length+200)+loopFactor p (childAdapterFactor p n k k)+2*p.length+31
def rawAdapterFactor (p : Program) (n B : Nat) := seedFactor p n B+p.length+19
def rawFactor (p : Program) (n B : Nat) := loopFactor p (rawAdapterFactor p n B)
def keepAdapterFactor (p : Program) (n : Nat) := progressFactor p n+p.length+13
def keepFactor (p : Program) (n : Nat) := loopFactor p (keepAdapterFactor p n)
def candidatesFactor (p : Program) (n B : Nat) := rawFactor p n B+keepFactor p n+2*p.length+35

theorem child_adapter_execution (p : Program) (code : FamilyCode p)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (a : Sampling.ColoringData n) (hg : a.GuessOnly) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [guessVal a,listVal [edgesVal g,stateVal s,listVal (vertices.map fun v => .nat v.val),.nat n]]
      childAdapterBody (stateVal (Sampling.pinChildC g s vertices a.query).1)
      (childAdapterFactor p n vertices.length a.depth*(Sampling.pinChildC g s vertices a.query).2) := by
  obtain ⟨t,ht,hT⟩ := pinChild_body_execution p code.h0 code.h1 code.h2 code.h3 code.h4 code.h5
    code.h7 code.h8 code.h9 code.h100 code.h101 code.h16 code.h250 code.h255 g s vertices a hg hs he
  let ctx := listVal [edgesVal g,stateVal s,listVal (vertices.map fun v => .nat v.val),.nat n]
  have args : Evals p [guessVal a,ctx]
      [contextField 0,contextField 1,contextField 2,.var 0,contextField 3]
      [edgesVal g,stateVal s,listVal (vertices.map fun v => .nat v.val),guessVal a,.nat n] 25 := by
    exact Evals.cons (Eval.fst (Eval.var rfl))
      (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
        (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
          (Evals.cons (Eval.var rfl)
            (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))) (Evals.nil _)))))
  have hall := Eval.call args code.h256 ht
  refine ⟨25+t+p.length+1,hall,?_⟩
  have hpos : 1≤(Sampling.pinChildC g s vertices a.query).2 := by simp only [Sampling.pinChildC]; omega
  have h := Nat.mul_le_mul_left (childAdapterFactor p n vertices.length a.depth) hpos
  unfold childAdapterFactor at *
  nlinarith

theorem seed_body_execution (p : Program) (code : FamilyCode p)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n))
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [edgesVal g,stateVal s,listVal (vertices.map fun v => .nat v.val),.nat n] seedBody
      (statesVal (Sampling.seedCandidatesDataC g s vertices).1)
      (seedFactor p n vertices.length*(Sampling.seedCandidatesDataC g s vertices).2) := by
  obtain ⟨te,heval,hE⟩ := colorings_operational_overhead p code.h100 code.h251 code.h252 code.h253 vertices
  let guesses := (Sampling.coloringsDataC vertices).1
  let ctx := listVal [edgesVal g,stateVal s,listVal (vertices.map fun v => .nat v.val),.nat n]
  have children : ∀a∈guesses, BoundedRun p [guessVal a,ctx] childAdapterBody
      (stateVal (Sampling.pinChildC g s vertices a.query).1)
      (childAdapterFactor p n vertices.length vertices.length*(Sampling.pinChildC g s vertices a.query).2) := by
    intro a ha
    have hd := Sampling.coloringsDataC_depth vertices a ha
    have h := child_adapter_execution p code g s vertices a hd.1 hs he
    simpa only [hd.2,ctx] using h
  obtain ⟨tm,hm,hM⟩ := map_loop_execution p 259 263 childAdapterBody code.h259 code.h263
    guessVal stateVal (fun a : Sampling.ColoringData n => Sampling.pinChildC g s vertices a.query)
    guesses ctx (childAdapterFactor p n vertices.length vertices.length) children
  let env0 := [edgesVal g,stateVal s,listVal (vertices.map fun v => .nat v.val),.nat n]
  let env1 := guessesVal guesses::env0
  have argsE : Evals p env0 [.var 2] [listVal (vertices.map fun v => .nat v.val)] 5 :=
    Evals.cons (Eval.var rfl) (Evals.nil _)
  have runE := Eval.call argsE code.h251 heval
  have argsM : Evals p env1 [.var 0,exprList [.var 1,.var 2,.var 3,.var 4]] [guessesVal guesses,ctx] 23 :=
    Evals.cons (Eval.var rfl) (Evals.cons
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl)
        (Eval.pair (Eval.var rfl) (Eval.nil _))))) (Evals.nil _))
  have runM := Eval.call argsM code.h259 hm
  have hall := Eval.letE runE runM
  refine ⟨5+te+p.length+1+(23+tm+p.length+1)+1,?_,?_⟩
  · simpa only [seedBody,Sampling.seedCandidatesDataC,statesVal,guesses,guessesVal,ctx,env0,env1] using hall
  · have hEF : (vertices.length+1)*(10*p.length+200)≤seedFactor p n vertices.length := by unfold seedFactor; omega
    have hMF : loopFactor p (childAdapterFactor p n vertices.length vertices.length)≤seedFactor p n vertices.length := by unfold seedFactor; omega
    have hE' := hE.trans (Nat.mul_le_mul_right (Sampling.coloringsDataC vertices).2 hEF)
    have hM' := hM.trans (Nat.mul_le_mul_right
      (Costed.mapM (fun a : Sampling.ColoringData n => Sampling.pinChildC g s vertices a.query) guesses).2 hMF)
    have hOver : 2*p.length+31≤seedFactor p n vertices.length := by unfold seedFactor; omega
    simp only [Sampling.seedCandidatesDataC]
    nlinarith

theorem seedFactor_mono (p : Program) (n a b : Nat) (h : a≤b) : seedFactor p n a≤seedFactor p n b := by
  unfold seedFactor childAdapterFactor pinChildBudget pinUnit loopFactor
  gcongr

theorem seed_adapter_execution (p : Program) (code : FamilyCode p)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (vertices : List (Fin n)) (B : Nat)
    (hB : vertices.length≤B) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [listVal (vertices.map fun v => .nat v.val),listVal [edgesVal g,stateVal s,.nat n]]
      seedAdapterBody (statesVal (Sampling.seedCandidatesDataC g s vertices).1)
      (rawAdapterFactor p n B*(Sampling.seedCandidatesDataC g s vertices).2) := by
  obtain ⟨t,ht,hT⟩ := seed_body_execution p code g s vertices hs he
  let ctx := listVal [edgesVal g,stateVal s,.nat n]
  have args : Evals p [listVal (vertices.map fun v => .nat v.val),ctx]
      [contextField 0,contextField 1,.var 0,contextField 2]
      [edgesVal g,stateVal s,listVal (vertices.map fun v => .nat v.val),.nat n] 18 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl)))) (Evals.nil _))))
  have hall := Eval.call args code.h258 ht
  refine ⟨18+t+p.length+1,hall,?_⟩
  have hT' := hT.trans (Nat.mul_le_mul_right (Sampling.seedCandidatesDataC g s vertices).2 (seedFactor_mono p n vertices.length B hB))
  have hpos : 1≤(Sampling.seedCandidatesDataC g s vertices).2 := by simp only [Sampling.seedCandidatesDataC]; omega
  have hOver := Nat.mul_le_mul_left (p.length+19) hpos
  unfold rawAdapterFactor
  nlinarith

theorem raw_body_execution (p : Program) (code : FamilyCode p)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (family : List (List (Fin n))) (B : Nat)
    (hB : ∀vs∈family,vs.length≤B) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [familyVal family,listVal [edgesVal g,stateVal s,.nat n]] rawBody
      (statesVal (Sampling.rawCandidatesDataC g s family).1)
      (rawFactor p n B*(Sampling.rawCandidatesDataC g s family).2) := by
  exact flat_loop_execution p 260 264 seedAdapterBody code.h260 code.h264 code.h100
    (fun vs : List (Fin n) => listVal (vs.map fun v => .nat v.val)) stateVal
    (Sampling.seedCandidatesDataC g s) family (listVal [edgesVal g,stateVal s,.nat n]) (rawAdapterFactor p n B)
    (by intro vs hv; exact seed_adapter_execution p code g s vs B (hB vs hv) hs he)

theorem progress_adapter_execution (p : Program) (code : FamilyCode p)
    {n : Nat} (s t : Exec.State n) (hs : s.length≤3*n) (ht : t.length≤3*n) :
    BoundedRun p [stateVal t,listVal [stateVal s,.nat n]] progressAdapterBody
      (boolVal (Sampling.progressC s t).1) (keepAdapterFactor p n*(Sampling.progressC s t).2) := by
  obtain ⟨u,hu,hU⟩ := progress_body_execution p code.h0 code.h10 code.h11 code.h12 code.h14 code.h15 code.h100 code.h101 s t hs ht
  let ctx := listVal [stateVal s,.nat n]
  have args : Evals p [stateVal t,ctx] [contextField 0,.var 0,contextField 1] [stateVal s,stateVal t,.nat n] 12 :=
    Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl))) (Evals.nil _)))
  have hall := Eval.call args code.h257 hu
  refine ⟨12+u+p.length+1,hall,?_⟩
  have hpos : 1≤(Sampling.progressC s t).2 := by simp only [Sampling.progressC]; omega
  have hOver := Nat.mul_le_mul_left (p.length+13) hpos
  unfold keepAdapterFactor
  nlinarith

theorem raw_states_size {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (family : List (List (Fin n)))
    (hs : s.length≤3*n) (t : Exec.State n) (ht : t∈(Sampling.rawCandidatesDataC g s family).1) : t.length≤3*n := by
  simp only [Sampling.rawCandidatesDataC,Costed.flatMapM_value,Sampling.seedCandidatesDataC,Costed.mapM_value] at ht
  obtain ⟨vs,hvs,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,ha,he⟩ := List.mem_map.mp ht
  subst t
  rw [Sampling.pinChildC_value]
  exact ((Exec.saturate_spec g (Exec.pin s vs (TwoSAT.eraseColoring a.query))).2.2.1).trans
    ((List.length_filter_le _ _).trans hs)

theorem keep_body_execution (p : Program) (code : FamilyCode p)
    {n : Nat} (s : Exec.State n) (states : List (Exec.State n))
    (hs : s.length≤3*n) (ht : ∀t∈states,t.length≤3*n) :
    BoundedRun p [statesVal states,listVal [stateVal s,.nat n]] keepBody
      (statesVal (Costed.filterM (Sampling.progressC s) states).1)
      (keepFactor p n*(Costed.filterM (Sampling.progressC s) states).2) := by
  exact filter_loop_execution p 261 265 progressAdapterBody code.h261 code.h265 stateVal
    (Sampling.progressC s) states (listVal [stateVal s,.nat n]) (keepAdapterFactor p n)
    (by intro t h; exact progress_adapter_execution p code s t hs (ht t h))

theorem candidates_body_execution (p : Program) (code : FamilyCode p)
    {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (family : List (List (Fin n))) (B : Nat)
    (hB : ∀vs∈family,vs.length≤B) (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun p [edgesVal g,stateVal s,familyVal family,.nat n] candidatesBody
      (statesVal (Sampling.candidatesDataC g s family).1)
      (candidatesFactor p n B*(Sampling.candidatesDataC g s family).2) := by
  obtain ⟨tr,hr,hR⟩ := raw_body_execution p code g s family B hB hs he
  let raw := (Sampling.rawCandidatesDataC g s family).1
  obtain ⟨tf,hf,hF⟩ := keep_body_execution p code s raw hs (by intro t ht; exact raw_states_size g s family hs t ht)
  let env0 := [edgesVal g,stateVal s,familyVal family,.nat n]
  let env1 := statesVal raw::env0
  have argsR : Evals p env0 [.var 2,exprList [.var 0,.var 1,.var 3]]
      [familyVal family,listVal [edgesVal g,stateVal s,.nat n]] 17 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl)
      (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil _)))) (Evals.nil _))
  have runR := Eval.call argsR code.h260 hr
  have argsF : Evals p env1 [.var 0,exprList [.var 2,.var 4]] [statesVal raw,listVal [stateVal s,.nat n]] 15 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.pair (Eval.var rfl) (Eval.pair (Eval.var rfl) (Eval.nil _))) (Evals.nil _))
  have runF := Eval.call argsF code.h261 hf
  have hall := Eval.letE runR runF
  refine ⟨17+tr+p.length+1+(15+tf+p.length+1)+1,?_,?_⟩
  · simpa only [candidatesBody,Sampling.candidatesDataC,raw,env0,env1] using hall
  · have hRR : rawFactor p n B≤candidatesFactor p n B := by unfold candidatesFactor; omega
    have hFF : keepFactor p n≤candidatesFactor p n B := by unfold candidatesFactor; omega
    have hR' := hR.trans (Nat.mul_le_mul_right (Sampling.rawCandidatesDataC g s family).2 hRR)
    have hF' := hF.trans (Nat.mul_le_mul_right (Costed.filterM (Sampling.progressC s) raw).2 hFF)
    have hOver : 2*p.length+35≤candidatesFactor p n B := by unfold candidatesFactor; omega
    simp only [Sampling.candidatesDataC]
    nlinarith

-- Explicit polynomial: the only exponents are the fixed integers 3, 5 and 10.
-- Its total degree in plen,n,B is at most 11. There is no input-dependent power.
def candidatesPolynomial (plen n B : Nat) : Nat :=
  (B+1)*(10*plen+200)+
  (B+1)*((plen+40+2*(1+(3*(n+2)+1)^3))*(B+1)+
    (2*(1+(2*(n+3)+2)^3)+plen+100)*(3*n+1)+3*plen+50)+
  100000000*(plen+1)*(n+5)^10+3000000*(plen+1)*(n+5)^5+
  4*(1+(3*(33*n+35)+1)^3)+24*plen+553

theorem candidatesFactor_polynomial (p : Program) (n B : Nat) :
    candidatesFactor p n B≤candidatesPolynomial p.length n B := by
  have hN := normalizeFactor_polynomial p n
  have hM := muTime_polynomial p n
  have hR : rejectFactor p n≤1000000*(p.length+1)*(n+5)^5 := by
    have hle : rejectFactor p n≤normalizeFactor p n := by unfold normalizeFactor; omega
    exact hle.trans hN
  unfold candidatesFactor rawFactor rawAdapterFactor seedFactor keepFactor keepAdapterFactor
    progressFactor childAdapterFactor pinChildBudget pinUnit queryFactor assignedFactor
    eqBudget scalarCeiling loopFactor candidatesPolynomial
  nlinarith

def familyProgram : Program := Catalog.extendedProgram++[
  (250,queryBody),(251,coloringsBody),(252,expandBody),(253,expandAllBody),
  (255,pinBody),(256,pinChildBody),(257,progressBody),(258,seedBody),(259,seedMapBody),
  (260,rawBody),(261,keepBody),(262,candidatesBody),(263,childAdapterBody),
  (264,seedAdapterBody),(265,progressAdapterBody)]

theorem family_program_code : FamilyCode familyProgram := by constructor <;> rfl

theorem closed_candidates_execution {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) (B : Nat) (hB : ∀vs∈family,vs.length≤B)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    BoundedRun familyProgram [edgesVal g,stateVal s,familyVal family,.nat n] candidatesBody
      (statesVal (Sampling.candidatesDataC g s family).1)
      (candidatesPolynomial familyProgram.length n B*(Sampling.candidatesDataC g s family).2) := by
  obtain ⟨t,ht,hT⟩ := candidates_body_execution familyProgram family_program_code g s family B hB hs he
  exact ⟨t,ht,hT.trans (Nat.mul_le_mul_right _ (candidatesFactor_polynomial familyProgram n B))⟩

theorem closed_candidates_pointer_execution {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (family : List (List (Fin n))) (B : Nat) (hB : ∀vs∈family,vs.length≤B)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n)
    (heap : CommonMemory14.Heap) (root : Nat)
    (hroot : CommonMemory14.EnvRoot heap [edgesVal g,stateVal s,familyVal family,.nat n] root) :
    ∃ U finalHeap out charge,
      Eval familyProgram [edgesVal g,stateVal s,familyVal family,.nat n] candidatesBody
        (statesVal (Sampling.candidatesDataC g s family).1) U ∧
      U≤candidatesPolynomial familyProgram.length n B*(Sampling.candidatesDataC g s family).2 ∧
      HeapControl14.Runs familyProgram (Code.codeWidth familyProgram candidatesBody) charge
        ⟨heap,.eval root candidatesBody,[]⟩ ⟨finalHeap,.ret out,[]⟩ ∧
      HeapControl14.DataRuns familyProgram ⟨heap,.eval root candidatesBody,[]⟩ ⟨finalHeap,.ret out,[]⟩ ∧
      CommonMemory14.Represents finalHeap out (statesVal (Sampling.candidatesDataC g s family).1) ∧
      (∀ q w, CommonMemory14.Represents heap q w → CommonMemory14.Represents finalHeap q w) ∧
      charge≤HeapControl14.machineCoefficient14*
        (CommonMemory14.bits heap+candidatesPolynomial familyProgram.length n B*
          (Sampling.candidatesDataC g s family).2+Code.codeWidth familyProgram candidatesBody+20)^30 := by
  obtain ⟨U,hu,hU⟩ := closed_candidates_execution g s family B hB hs he
  obtain ⟨h',out,charge,run,data,halt,hout,live,hlen,haddr,hbits,hcost⟩ :=
    HeapControl14.eval_pointer_execution hu heap root hroot
  refine ⟨U,h',out,charge,hu,hU,run,data,hout,live,?_⟩
  exact hcost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 30))

end SmallDiameterColoring.SIM14.Family15
