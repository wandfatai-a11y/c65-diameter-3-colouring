import SmallDiameterColoring.C65OrdinaryControlFrames20
import SmallDiameterColoring.C65OrdinaryPreliminaryBounds20
import SmallDiameterColoring.C65GainOrdinaryTrial20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec D3 Solver18 Preliminary18 FiniteQuotient18 Ordinary20 SIM14 SIM14.Propagation SIM14.Arithmetic
open SIM14.Catalog20 SIM14.Family15 SamplingCost19 GeometryRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem brLet20 {P : Program} {env : List Value} {a b : Expr} {v w : Value} {A B : Nat}
    (ha : BoundedRun P env a v A) (hb : BoundedRun P (v::env) b w B) :
    BoundedRun P env (.letE a b) w (A+B+1) := by
  obtain ⟨ta,ea,ba⟩:=ha;obtain ⟨tb,eb,bb⟩:=hb
  exact ⟨_,Eval.letE ea eb,by omega⟩
private theorem brZero20 {P : Program} {env : List Value} {c a b : Expr} {w : Value} {A B : Nat}
    (ha : BoundedRun P env c (.nat 0) A) (hb : BoundedRun P env b w B) :
    BoundedRun P env (.ite c a b) w (A+B+1) := by
  obtain ⟨ta,ea,ba⟩:=ha;obtain ⟨tb,eb,bb⟩:=hb
  exact ⟨_,Eval.ite_zero ea eb,by omega⟩
private theorem brOne20 {P : Program} {env : List Value} {c a b : Expr} {w : Value} {A B : Nat}
    (ha : BoundedRun P env c (.nat 1) A) (hb : BoundedRun P env a w B) :
    BoundedRun P env (.ite c a b) w (A+B+2) := by
  obtain ⟨ta,ea,ba⟩:=ha;obtain ⟨tb,eb,bb⟩:=hb
  exact ⟨_,Eval.ite_pos (by decide : (1:Nat)≠0) ea eb,by simp only [Nat.size_one];omega⟩
private theorem brCall20 {P : Program} {env args : List Value} {es : List Expr} {label : Nat}
    {body : Expr} {v : Value} {A B : Nat} (ha : Evals P env es args A)
    (code : lookup P label=some body) (hb : BoundedRun P args body v B) :
    BoundedRun P env (.call label es) v (A+B+P.length+1) := by
  obtain ⟨t,e,b⟩:=hb
  exact ⟨_,Eval.call ha code e,by omega⟩

def nativeEqualityBranches20 (p : Problem18) (v z : Fin p.vertices) : List (NativeBranch20 p) :=
  (nativeEquality20 p v z).toList.filter (fun b=> !reject b.child.state)
def nativeEqualityVal20 (p : Problem18) (v z : Fin p.vertices) : Value :=
  listVal ((nativeEqualityBranches20 p v z).map NativeBranch20.value)

def equalityPackBody20 : Expr := .pair
  (.pair (exprList [.var 1,.fst (.fst (.var 0)),.snd (.fst (.var 0))])
    (exprList [.lit 1,.var 5,.var 6,.var 7])) .nil

def guardedEqualityBody20 : Expr := .ite (.bin .eq (.var 2) (.var 3)) .nil
  (.letE (.call 9800 [.var 0,.var 2,.var 3])
    (.ite (.var 0) .nil
      (.letE (.bin .sub (.var 5) (.lit 1))
        (.letE (.call 9647 [.var 0,.var 4,.var 5,.var 2,.var 3])
          (.ite (.isnil (.var 0)) .nil equalityPackBody20)))))

def nativeEqualityTime20 (P : Program) (n edges : Nat) : Nat :=
  (P.length+1)*(10:Nat)^95*(n+10)^36+edgeFactor20 P n*edgeBudget19 n edges+
    2*scalarCeiling (n+3)+3*P.length+1000

theorem native_equality_value20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (v z : Fin (k+1)) (hne : v≠z) (hn : ¬G.graph.Adj v z) :
    Gain.Physical20.equalityTrialValue20 ⟨k+1,G,s⟩ v z=
      if reject (NativeBranch20.merge G s v z hne).child.state then .nil else
        .pair (.pair (edgesVal (NativeBranch20.merge G s v z hne).child.graph)
          (stateVal (NativeBranch20.merge G s v z hne).child.state)) .nil := by
  unfold Gain.Physical20.equalityTrialValue20 equalityTrial18
  simp only [dif_pos hne,if_pos hn]
  dsimp only [Option.filter,Gain.Physical20.problemPairValue20,NativeBranch20.child]
  cases rejected : reject (saturate (quotientGraph18 G v z hne) (quotientState18 s v z hne)) <;>
    simp [rejected]

theorem guarded_equality_execution20 {n : Nat} (P : Program)
    (source : PreservesLookup20 Gain.Physical20.ordinaryQuotientProgram20 P)
    (h0 : lookup P 0=some memPairBody) (h9800 : lookup P 9800=some edgeBody20)
    (h9647 : lookup P 9647=some Gain.Physical20.ordinaryChildBody20)
    (G : EGraph n) (s : State n) (v z : Fin n) (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    BoundedRun P [edgesVal G,stateVal s,.nat v.val,.nat z.val,.nat n] guardedEqualityBody20
      (nativeEqualityVal20 ⟨n,G,s⟩ v z) (nativeEqualityTime20 P n G.edges.length) := by
  cases n with
  | zero =>exact Fin.elim0 v
  | succ k =>
    let env0 := [edgesVal G,stateVal s,Value.nat v.val,.nat z.val,.nat (k+1)]
    have compare : Eval P env0 (.bin .eq (.var 2) (.var 3))
        (.nat (if v=z then 1 else 0)) (7+scalarCost .eq v.val z.val) := by
      convert Eval.bin .eq (Eval.var (p:=P) (rfl : env0[2]?=some (.nat v.val)))
        (Eval.var (p:=P) (rfl : env0[3]?=some (.nat z.val))) using 1 <;>
        simp only [evalOp,Fin.ext_iff]
    have feeEq : scalarCost .eq v.val z.val≤scalarCeiling (k+1+3) := by
      apply scalarCost_bound .eq _ _ (k+1+5) (by have:=v.isLt;omega) (by have:=z.isLt;omega)
      simp only [evalOp];split <;> omega
    by_cases hne : v≠z
    · have cmp : BoundedRun P env0 (.bin .eq (.var 2) (.var 3)) (.nat 0) (7+scalarCeiling (k+1+3)) :=
        ⟨_,by simpa only [if_neg hne] using compare,by omega⟩
      obtain ⟨te,ee,be⟩ := edge_eval20 P h0 G v z
      rw [edge_value19] at ee
      have argsE : Evals P env0 [.var 0,.var 2,.var 3] [edgesVal G,.nat v.val,.nat z.val] 12 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
      have edge := Eval.call argsE h9800 ee
      have edgeBound := be.trans (Nat.mul_le_mul_left _ (edge_bound19 G v z))
      by_cases adj : G.graph.Adj v z
      · have callE : BoundedRun P env0 (.call 9800 [.var 0,.var 2,.var 3]) (.nat 1)
            (edgeFactor20 P (k+1)*edgeBudget19 (k+1) G.edges.length+P.length+13) :=
          ⟨_,by simpa only [adj,decide_true,boolVal] using edge,by omega⟩
        let envE := Value.nat 1::env0
        have check : BoundedRun P envE (.var 0) (.nat 1) 1 := ⟨_,Eval.var rfl,by omega⟩
        have nilRun : BoundedRun P envE Expr.nil Value.nil 1 := ⟨_,Eval.nil _,by omega⟩
        have finish := brZero20 (a:=Expr.nil) cmp (brLet20 callE (brOne20 (b:=Expr.letE (.bin .sub (.var 5) (.lit 1))
          (.letE (.call 9647 [.var 0,.var 4,.var 5,.var 2,.var 3])
            (.ite (.isnil (.var 0)) .nil equalityPackBody20))) check nilRun))
        obtain ⟨t,run,bound⟩ := finish
        refine ⟨t,?_,?_⟩
        · simpa only [guardedEqualityBody20,nativeEqualityVal20,nativeEqualityBranches20,nativeEquality20,
            dif_pos hne,if_neg (not_not_intro adj),Option.toList_none,List.filter_nil,List.map_nil,listVal] using run
        · unfold nativeEqualityTime20;omega
      · have callE : BoundedRun P env0 (.call 9800 [.var 0,.var 2,.var 3]) (.nat 0)
            (edgeFactor20 P (k+1)*edgeBudget19 (k+1) G.edges.length+P.length+13) :=
          ⟨_,by simpa only [adj,decide_false,boolVal] using edge,by omega⟩
        let envE := Value.nat 0::env0
        have feeSub : scalarCost .sub (k+1) 1≤scalarCeiling (k+1+3) := by
          apply scalarCost_bound .sub _ _ (k+1+5) (by omega) (by omega)
          simp only [evalOp];omega
        have sub : BoundedRun P envE (.bin .sub (.var 5) (.lit 1)) (.nat k)
            (8+scalarCeiling (k+1+3)) := by
          have run := Eval.bin .sub (Eval.var (p:=P) (rfl : envE[5]?=some (.nat (k+1)))) (Eval.lit envE 1)
          refine ⟨5+1+((1:Nat).size+1)+scalarCost .sub (k+1) 1,?_,?_⟩
          · simpa only [evalOp,Nat.add_sub_cancel] using run
          · simp only [Nat.size_one];omega
        let b : NativeBranch20 ⟨k+1,G,s⟩ := .merge G s v z hne
        obtain ⟨tq,eq,bq⟩ := Gain.Physical20.ordinary_equality_trial_execution20 G s v z hne adj hs he
        obtain ⟨uq,translated,paid⟩ := eval_transport20 source eq
        rw [native_equality_value20 G s v z hne adj] at translated
        change Eval P [.nat k,.nat v.val,.nat z.val,edgesVal G,stateVal s]
          Gain.Physical20.ordinaryChildBody20
          (if reject b.child.state then .nil else .pair (.pair (edgesVal b.child.graph) (stateVal b.child.state)) .nil) uq at translated
        have qBound : uq≤(P.length+1)*(10:Nat)^95*(k+1+10)^36 := by
          have paid' := paid.trans (Nat.mul_le_mul_left (P.length+1) bq)
          simpa only [show k+1+10=k+11 by omega,Nat.mul_assoc] using paid'
        let envK := Value.nat k::envE
        have argsQ : Evals P envK [.var 0,.var 4,.var 5,.var 2,.var 3]
            [.nat k,.nat v.val,.nat z.val,edgesVal G,stateVal s] 25 :=
          Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
            (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
        cases rejected : reject b.child.state with
        | true =>
          rw [rejected] at translated
          have qRun : BoundedRun P envK (.call 9647 [.var 0,.var 4,.var 5,.var 2,.var 3]) .nil
              ((P.length+1)*(10:Nat)^95*(k+1+10)^36+P.length+26) := by
            refine ⟨25+uq+P.length+1,Eval.call argsQ h9647 ?_,?_⟩
            · simpa only [←show b=NativeBranch20.merge G s v z hne from rfl,rejected,ite_true] using translated
            · omega
          let envQ := Value.nil::envK
          have test : BoundedRun P envQ (.isnil (.var 0)) (.nat 1) 2 := ⟨_,Eval.isnil_nil (Eval.var rfl),by omega⟩
          have no : BoundedRun P envQ Expr.nil Value.nil 1 := ⟨_,Eval.nil _,by omega⟩
          have edgeTest : BoundedRun P envE (.var 0) (.nat 0) 1 := ⟨_,Eval.var rfl,by omega⟩
          have full := brZero20 (a:=Expr.nil) cmp (brLet20 callE
            (brZero20 (a:=Expr.nil) edgeTest (brLet20 sub (brLet20 qRun (brOne20 (b:=equalityPackBody20) test no)))))
          obtain ⟨t,run,bound⟩ := full
          refine ⟨t,?_,?_⟩
          · simpa only [guardedEqualityBody20,nativeEqualityVal20,nativeEqualityBranches20,nativeEquality20,
              dif_pos hne,if_pos adj,Option.toList_some,List.filter_cons,List.filter_nil,rejected,
              Bool.not_true,Bool.false_eq_true,if_false,List.map_nil,listVal,b] using run
          · unfold nativeEqualityTime20;omega
        | false =>
          rw [rejected] at translated
          let child := b.child
          let result : Value := .pair (.pair (edgesVal child.graph) (stateVal child.state)) .nil
          have qRun : BoundedRun P envK (.call 9647 [.var 0,.var 4,.var 5,.var 2,.var 3]) result
              ((P.length+1)*(10:Nat)^95*(k+1+10)^36+P.length+26) := by
            refine ⟨25+uq+P.length+1,Eval.call argsQ h9647 ?_,?_⟩
            · simpa only [←show b=NativeBranch20.merge G s v z hne from rfl,rejected,ite_false] using translated
            · omega
          let envQ := result::envK
          have test : BoundedRun P envQ (.isnil (.var 0)) (.nat 0) 2 := ⟨_,Eval.isnil_pair (Eval.var rfl),by omega⟩
          have output : Eval P envQ equalityPackBody20 (listVal [b.value]) 43 := by
            simpa only [equalityPackBody20,exprList,listVal,NativeBranch20.value,NativeBranch20.frameVal,
              NativeBranch20.child,problemVal20,child,b,Nat.size_one,Nat.reduceAdd] using
              Eval.pair (Eval.pair
                (Eval.pair (Eval.var (p:=P) (i:=1) rfl) (Eval.pair (Eval.fst (Eval.fst (Eval.var (p:=P) (i:=0) rfl)))
                  (Eval.pair (Eval.snd (Eval.fst (Eval.var (p:=P) (i:=0) rfl))) (Eval.nil _))))
                (Eval.pair (Eval.lit _ 1) (Eval.pair (Eval.var (p:=P) (i:=5) rfl)
                  (Eval.pair (Eval.var (p:=P) (i:=6) rfl) (Eval.pair (Eval.var (p:=P) (i:=7) rfl) (Eval.nil _)))))) (Eval.nil _)
          have out : BoundedRun P envQ equalityPackBody20 (listVal [b.value]) 43 := ⟨43,output,le_rfl⟩
          have edgeTest : BoundedRun P envE (.var 0) (.nat 0) 1 := ⟨_,Eval.var rfl,by omega⟩
          have full := brZero20 (a:=Expr.nil) cmp (brLet20 callE
            (brZero20 (a:=Expr.nil) edgeTest (brLet20 sub (brLet20 qRun (brZero20 (a:=Expr.nil) test out)))))
          obtain ⟨t,run,bound⟩ := full
          refine ⟨t,?_,?_⟩
          · simpa only [guardedEqualityBody20,nativeEqualityVal20,nativeEqualityBranches20,nativeEquality20,
              dif_pos hne,if_pos adj,Option.toList_some,List.filter_cons,List.filter_nil,rejected,
              Bool.not_false,if_true,List.map_cons,List.map_nil,b] using run
          · unfold nativeEqualityTime20;omega
    · have eqv : v=z := by simpa using hne
      have cmp : BoundedRun P env0 (.bin .eq (.var 2) (.var 3)) (.nat 1) (7+scalarCeiling (k+1+3)) :=
        ⟨_,by simpa only [if_pos eqv] using compare,by omega⟩
      have no : BoundedRun P env0 Expr.nil Value.nil 1 := ⟨_,Eval.nil _,by omega⟩
      obtain ⟨t,run,bound⟩ := brOne20 (b:= Expr.letE (.call 9800 [.var 0,.var 2,.var 3])
        (.ite (.var 0) .nil (.letE (.bin .sub (.var 5) (.lit 1))
          (.letE (.call 9647 [.var 0,.var 4,.var 5,.var 2,.var 3]) (.ite (.isnil (.var 0)) .nil equalityPackBody20))))) cmp no
      refine ⟨t,?_,?_⟩
      · simpa only [guardedEqualityBody20,nativeEqualityVal20,nativeEqualityBranches20,nativeEquality20,
          dif_neg hne,Option.toList_none,List.filter_nil,List.map_nil,listVal] using run
      · unfold nativeEqualityTime20;omega


def choiceEqualityBranches20 (p : Problem18) : Choice18 p.vertices → List (NativeBranch20 p)
  | .b4 v z =>nativeEqualityBranches20 p v z
  | _ =>[]
def choiceEqualityVal20 (p : Problem18) (r : Choice18 p.vertices) : Value :=
  listVal ((choiceEqualityBranches20 p r).map NativeBranch20.value)
def choiceEqualityArgs20 : List Expr := [.var 0,.var 1,.fst (.snd (.var 2)),.snd (.snd (.var 2)),.var 3]
def choiceEqualityBody20 : Expr := .ite (straightTagTest20 4) (.call 9510 choiceEqualityArgs20) .nil

def nativePreliminaryBody20 : Expr := .letE (.call 9346 [.var 0,.var 1,.var 2])
  (.ite (.isnil (.var 0)) .nil
    (.letE (.call 9501 [.snd (.fst (.var 0)),.pair (.var 1) (.var 3)])
      (.letE (.call 9513 [.var 2,.var 3,.fst (.fst (.var 1)),.var 4])
        (.letE (.call 100 [.var 1,.var 0]) (.pair (.var 0) .nil)))))

def nativePrelimEntries20 : Program := [(9510,guardedEqualityBody20),(9513,choiceEqualityBody20),(9514,nativePreliminaryBody20)]

def nativePreliminaryOptionVal20 (p : Problem18) : Value :=
  match select18 p.graph p.state with
  | none => .nil
  | some r => .pair (listVal ((nativePreliminary20 p r).map NativeBranch20.value)) .nil

structure NativePreliminaryCode20 (P : Program) : Prop where
  preliminary : PreservesLookup20 preliminaryTrialProgram20 P
  quotient : PreservesLookup20 Gain.Physical20.ordinaryQuotientProgram20 P
  h0 : lookup P 0=some memPairBody
  h100 : lookup P 100=some appendBody
  h9500 : lookup P 9500=some packStateBody20
  h9501 : lookup P 9501=some packStatesBody20
  h9800 : lookup P 9800=some edgeBody20
  h9647 : lookup P 9647=some Gain.Physical20.ordinaryChildBody20
  h9510 : lookup P 9510=some guardedEqualityBody20
  h9513 : lookup P 9513=some choiceEqualityBody20

def choiceEqualityTime20 (P : Program) (n edges : Nat) : Nat := nativeEqualityTime20 P n edges+P.length+2400

def nativePreliminaryTime20 (P : Program) (n edges : Nat) : Nat :=
  (P.length+1)*preliminaryTrialCoefficient20*(n+20)^40+
    25*loopFactor P 15+nativeEqualityTime20 P n edges+appendTime P 6+9*P.length+10000

theorem choice_equality_execution20 (P : Program) (code : NativePreliminaryCode20 P)
    (p : Problem18) (canonical : Ordinary19.Canonical19 p) (r : Choice18 p.vertices) :
    BoundedRun P [edgesVal p.graph,stateVal p.state,choiceVal20 r,.nat p.vertices] choiceEqualityBody20
      (choiceEqualityVal20 p r) (choiceEqualityTime20 P p.vertices p.graph.edges.length) := by
  cases r with

  | b1 v =>
    let env := [edgesVal p.graph,stateVal p.state,choiceVal20 (.b1 v),Value.nat p.vertices]
    have test : BoundedRun P env (straightTagTest20 4) (.nat 0) (tagTime20 1 4) := by
      refine ⟨_,?_,le_rfl⟩
      simpa only [choiceTag20,Nat.reduceEqDiff,decide_false,boolVal] using straight_tag_execution20 P p.graph p.state (.b1 v) 4
    have nilRun : BoundedRun P env Expr.nil Value.nil 1 := ⟨_,Eval.nil _,le_rfl⟩
    obtain ⟨t,run,bound⟩ := brZero20 (a:=Expr.call 9510 choiceEqualityArgs20) test nilRun
    refine ⟨t,run,?_⟩
    have tagBound := tag_time_bound20 1 4 (by decide) (by decide)
    unfold choiceEqualityTime20
    omega
  | b2 v =>
    let env := [edgesVal p.graph,stateVal p.state,choiceVal20 (.b2 v),Value.nat p.vertices]
    have test : BoundedRun P env (straightTagTest20 4) (.nat 0) (tagTime20 2 4) := by
      refine ⟨_,?_,le_rfl⟩
      simpa only [choiceTag20,Nat.reduceEqDiff,decide_false,boolVal] using straight_tag_execution20 P p.graph p.state (.b2 v) 4
    have nilRun : BoundedRun P env Expr.nil Value.nil 1 := ⟨_,Eval.nil _,le_rfl⟩
    obtain ⟨t,run,bound⟩ := brZero20 (a:=Expr.call 9510 choiceEqualityArgs20) test nilRun
    refine ⟨t,run,?_⟩
    have tagBound := tag_time_bound20 2 4 (by decide) (by decide)
    unfold choiceEqualityTime20
    omega
  | b3 v =>
    let env := [edgesVal p.graph,stateVal p.state,choiceVal20 (.b3 v),Value.nat p.vertices]
    have test : BoundedRun P env (straightTagTest20 4) (.nat 0) (tagTime20 3 4) := by
      refine ⟨_,?_,le_rfl⟩
      simpa only [choiceTag20,Nat.reduceEqDiff,decide_false,boolVal] using straight_tag_execution20 P p.graph p.state (.b3 v) 4
    have nilRun : BoundedRun P env Expr.nil Value.nil 1 := ⟨_,Eval.nil _,le_rfl⟩
    obtain ⟨t,run,bound⟩ := brZero20 (a:=Expr.call 9510 choiceEqualityArgs20) test nilRun
    refine ⟨t,run,?_⟩
    have tagBound := tag_time_bound20 3 4 (by decide) (by decide)
    unfold choiceEqualityTime20
    omega
  | b4 v z =>
    let env := [edgesVal p.graph,stateVal p.state,choiceVal20 (.b4 v z),Value.nat p.vertices]
    have test : BoundedRun P env (straightTagTest20 4) (.nat 1) (tagTime20 4 4) := by
      refine ⟨_,?_,le_rfl⟩
      simpa only [choiceTag20,decide_true,boolVal] using straight_tag_execution20 P p.graph p.state (.b4 v z) 4
    obtain ⟨tq,eq,bq⟩ := guarded_equality_execution20 P code.quotient code.h0 code.h9800 code.h9647
      p.graph p.state v z canonical.1 canonical.2
    have args : Evals P env choiceEqualityArgs20
        [edgesVal p.graph,stateVal p.state,.nat v.val,.nat z.val,.nat p.vertices] 23 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
        (Evals.cons (Eval.snd (Eval.snd (Eval.var rfl))) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
    have call : BoundedRun P env (.call 9510 choiceEqualityArgs20)
        (nativeEqualityVal20 p v z) (23+nativeEqualityTime20 P p.vertices p.graph.edges.length+P.length+1) :=
      ⟨_,Eval.call args code.h9510 eq,by omega⟩
    obtain ⟨t,run,bound⟩ := brOne20 (b:=Expr.nil) test call
    refine ⟨t,run,?_⟩
    have tagBound := tag_time_bound20 4 4 (by decide) (by decide)
    unfold choiceEqualityTime20
    omega

theorem native_preliminary_execution20 (P : Program) (code : NativePreliminaryCode20 P)
    (p : Problem18) (canonical : Ordinary19.Canonical19 p) :
    BoundedRun P [edgesVal p.graph,stateVal p.state,.nat p.vertices] nativePreliminaryBody20
      (nativePreliminaryOptionVal20 p) (nativePreliminaryTime20 P p.vertices p.graph.edges.length) := by
  let env0 := [edgesVal p.graph,stateVal p.state,Value.nat p.vertices]
  obtain ⟨ts,es,bs⟩ := preliminary_trial_closed_polynomial_eval20 p.graph p.state canonical.1 canonical.2
  obtain ⟨us,selected,paid⟩ := eval_transport20 code.preliminary es
  have selectPaid : us≤(P.length+1)*preliminaryTrialCoefficient20*(p.vertices+20)^40 := by
    simpa only [Nat.mul_assoc] using paid.trans (Nat.mul_le_mul_left (P.length+1) bs)
  have argsS : Evals P env0 [.var 0,.var 1,.var 2] [edgesVal p.graph,stateVal p.state,.nat p.vertices] 10 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have call := Eval.call argsS (code.preliminary 9346 preliminaryTrialBody20 rfl) selected
  cases found : select18 p.graph p.state with
  | none =>
    simp only [preliminaryTrialValue20,found] at call
    let env := Value.nil::env0
    have test : BoundedRun P env (.isnil (.var 0)) (.nat 1) 2 := ⟨_,Eval.isnil_nil (Eval.var rfl),le_rfl⟩
    have no : BoundedRun P env Expr.nil Value.nil 1 := ⟨_,Eval.nil _,le_rfl⟩
    have first : BoundedRun P env0 (.call 9346 [.var 0,.var 1,.var 2]) .nil
        ((P.length+1)*preliminaryTrialCoefficient20*(p.vertices+20)^40+P.length+11) := ⟨_,call,by omega⟩
    have finish := brLet20 first (brOne20 (b:=Expr.letE (.call 9501 [.snd (.fst (.var 0)),.pair (.var 1) (.var 3)])
      (.letE (.call 9513 [.var 2,.var 3,.fst (.fst (.var 1)),.var 4])
        (.letE (.call 100 [.var 1,.var 0]) (.pair (.var 0) .nil)))) test no)
    obtain ⟨t,run,bound⟩ := finish
    refine ⟨t,?_,?_⟩
    · simpa only [nativePreliminaryBody20,nativePreliminaryOptionVal20,found] using run
    · unfold nativePreliminaryTime20;omega
  | some r =>
    simp only [preliminaryTrialValue20,found] at call
    let states := straightChildren18 p.graph p.state r
    let xs := (states.map (NativeBranch20.same p)).map NativeBranch20.value
    let ys := (choiceEqualityBranches20 p r).map NativeBranch20.value
    let selectedValue := Value.pair (.pair (choiceVal20 r) (statesVal15 states)) .nil
    let env1 := selectedValue::env0
    have first : BoundedRun P env0 (.call 9346 [.var 0,.var 1,.var 2]) selectedValue
        ((P.length+1)*preliminaryTrialCoefficient20*(p.vertices+20)^40+P.length+11) := ⟨_,call,by omega⟩
    have statesLen : states.length≤6 := straight_children_length18 p.graph p.state r
    obtain ⟨tp,ep,bp⟩ := pack_states_execution20 P code.h9500 code.h9501 p states
    have packArgs : Evals P env1 [.snd (.fst (.var 0)),.pair (.var 1) (.var 3)]
        [statesVal15 states,sameFrameCtx20 p] 13 :=
      Evals.cons (Eval.snd (Eval.fst (Eval.var rfl)))
        (Evals.cons (Eval.pair (Eval.var rfl) (Eval.var rfl)) (Evals.nil _))
    have packBound := bp.trans (Nat.mul_le_mul_left (loopFactor P 15) (show 4*states.length+1≤25 by omega))
    have pack : BoundedRun P env1 (.call 9501 [.snd (.fst (.var 0)),.pair (.var 1) (.var 3)])
        (listVal xs) (25*loopFactor P 15+P.length+14) := by
      have ep' : Eval P [statesVal15 states,sameFrameCtx20 p] packStatesBody20 (listVal xs) tp := by
        simpa only [sameBranchesVal20,xs,List.map_map,Function.comp_def] using ep
      refine ⟨13+tp+P.length+1,Eval.call packArgs code.h9501 ep',?_⟩
      nlinarith
    let env2 := listVal xs::env1
    obtain ⟨te,ee,be⟩ := choice_equality_execution20 P code p canonical r
    have eqArgs : Evals P env2 [.var 2,.var 3,.fst (.fst (.var 1)),.var 4]
        [edgesVal p.graph,stateVal p.state,choiceVal20 r,.nat p.vertices] 21 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.fst (Eval.fst (Eval.var rfl)))
        (Evals.cons (Eval.var rfl) (Evals.nil _))))
    have equality : BoundedRun P env2 (.call 9513 [.var 2,.var 3,.fst (.fst (.var 1)),.var 4])
        (listVal ys) (21+choiceEqualityTime20 P p.vertices p.graph.edges.length+P.length+1) :=
      ⟨_,Eval.call eqArgs code.h9513 ee,by omega⟩
    let env3 := listVal ys::env2
    have appArgs : Evals P env3 [.var 1,.var 0] [listVal xs,listVal ys] 6 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have app := append_body_execution P code.h100 xs ys
    have xsLen : xs.length≤6 := by simpa only [xs,List.length_map] using statesLen
    have appBound : appendTime P xs.length≤appendTime P 6 := by unfold appendTime;gcongr
    have append : BoundedRun P env3 (.call 100 [.var 1,.var 0]) (listVal (xs++ys))
        (6+appendTime P 6+P.length+1) := ⟨_,Eval.call appArgs code.h100 app,by omega⟩
    let env4 := listVal (xs++ys)::env3
    have output : BoundedRun P env4 (.pair (.var 0) .nil) (.pair (listVal (xs++ys)) .nil) 3 :=
      ⟨_,Eval.pair (Eval.var rfl) (Eval.nil _),le_rfl⟩
    have test : BoundedRun P env1 (.isnil (.var 0)) (.nat 0) 2 := ⟨_,Eval.isnil_pair (Eval.var rfl),le_rfl⟩
    have full := brLet20 first (brZero20 (a:=Expr.nil) test
      (brLet20 pack (brLet20 equality (brLet20 append output))))
    obtain ⟨t,run,bound⟩ := full
    have flat : (nativePreliminary20 p r).map NativeBranch20.value=xs++ys := by
      cases r <;> simp only [nativePreliminary20,choiceEqualityBranches20,nativeEqualityBranches20,
        List.map_append,List.map_map,Function.comp_def,states,xs,ys]
    refine ⟨t,?_,?_⟩
    · simpa only [nativePreliminaryBody20,nativePreliminaryOptionVal20,found,flat] using run
    · unfold nativePreliminaryTime20 choiceEqualityTime20 at *
      omega

end SmallDiameterColoring.D3C65.OrdinaryControl20
