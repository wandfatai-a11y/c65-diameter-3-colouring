import SmallDiameterColoring.C65SamplingSelect20
import SmallDiameterColoring.C65SamplingGuards20
import SmallDiameterColoring.C65LinkedCatalog20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19 Catalog20
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem weaken_run20 {P : Program} {env : List Value} {e : Expr} {v : Value} {A B : Nat}
    (h:BoundedRun P env e v A) (bound:A≤B) : BoundedRun P env e v B := by
  obtain ⟨t,ht,hT⟩:=h;exact ⟨t,ht,hT.trans bound⟩

theorem let_run20 {P : Program} {env : List Value} {e body : Expr} {v w : Value} {A B : Nat}
    (a:BoundedRun P env e v A) (b:BoundedRun P (v::env) body w B) :
    BoundedRun P env (.letE e body) w (A+B+1) := by
  obtain ⟨ta,ha,hA⟩:=a;obtain ⟨tb,hb,hB⟩:=b
  exact ⟨ta+tb+1,Eval.letE ha hb,by omega⟩

theorem call_run20 {P : Program} {env args : List Value} {es : List Expr} {body : Expr} {v : Value} {label t B : Nat}
    (a:Evals P env es args t) (code:lookup P label=some body) (h:BoundedRun P args body v B) :
    BoundedRun P env (.call label es) v (t+B+P.length+1) := by
  obtain ⟨u,hu,hU⟩:=h;exact ⟨t+u+P.length+1,Eval.call a code hu,by omega⟩

theorem true_run20 {P : Program} {env : List Value} {e yes no : Expr} {v : Value} {A B : Nat}
    (a:BoundedRun P env e (.nat 1) A) (b:BoundedRun P env yes v B) :
    BoundedRun P env (.ite e yes no) v (A+B+2) := by
  obtain ⟨ta,ha,hA⟩:=a;obtain ⟨tb,hb,hB⟩:=b
  refine ⟨ta+tb+2,?_,by omega⟩
  simpa only [Nat.size_one,Nat.reduceAdd,Nat.add_assoc] using Eval.ite_pos (no:=no) (by decide:(1:Nat)≠0) ha hb

theorem false_run20 {P : Program} {env : List Value} {e yes no : Expr} {v : Value} {A B : Nat}
    (a:BoundedRun P env e (.nat 0) A) (b:BoundedRun P env no v B) :
    BoundedRun P env (.ite e yes no) v (A+B+1) := by
  obtain ⟨ta,ha,hA⟩:=a;obtain ⟨tb,hb,hB⟩:=b
  exact ⟨ta+tb+1,Eval.ite_zero (yes:=yes) ha hb,by omega⟩

theorem long_child_linked20 {n : Nat} (P : Program) (preserves:PreservesLookup20 rulesProgram15 P)
    (G : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    BoundedRun P [edgesVal G,stateVal s,pairVal (indexPair (v,c)),.nat n] childBody
      (stateVal (longChild19 G s v c).1) ((P.length+1)*(longChild19 G s v c).2) := by
  obtain ⟨t,ht,hT⟩:=long_child_execution19 G s v c
  obtain ⟨u,hu,hU⟩:=eval_transport20 preserves ht
  exact ⟨u,hu,hU.trans (Nat.mul_le_mul_left _ hT)⟩

theorem short_child_linked20 {n : Nat} (P : Program) (preserves:PreservesLookup20 rulesProgram15 P)
    (G : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    BoundedRun P [edgesVal G,stateVal s,pairVal (indexPair (v,c)),.nat n] shortChildBody15
      (stateVal (shortChild19 G s v c).1) ((P.length+1)*(shortChild19 G s v c).2) := by
  obtain ⟨t,ht,hT⟩:=short_child_execution19 G s v c
  obtain ⟨u,hu,hU⟩:=eval_transport20 preserves ht
  exact ⟨u,hu,hU.trans (Nat.mul_le_mul_left _ hT)⟩

def treeVal20 {n : Nat} : Controller18.PhaseTree18 n→Value
  | .rejected s => .pair (.nat 0) (stateVal s)
  | .exit s => .pair (.nat 1) (stateVal s)
  | .step s v c left right => .pair (.nat 2)
      (.pair (stateVal s) (.pair (pivotColorVal20 (v,c)) (.pair (treeVal20 left) (treeVal20 right))))

def growResultBody20 : Expr :=
  .pair (.lit 2) (.pair (.var 11) (.pair (.var 5) (.pair (.var 1) (.var 0))))

def growDescBody20 : Expr := .letE (.fst (.var 0))
  (.letE (.bin .sub (.var 9) (.lit 1))
    (.letE (.call 39 [.var 5,.var 7,.var 1,.var 9])
      (.letE (.call 17 [.var 6,.var 8,.var 2,.var 10])
        (.letE (.call 9493 [.var 7,.var 8,.var 1,.var 10,.var 11,.var 2])
          (.letE (.call 9493 [.var 8,.var 9,.var 1,.var 11,.var 12,.var 3]) growResultBody20)))))

def growAfterSelect20 : Expr := .ite (.isnil (.var 0)) (.pair (.lit 1) (.var 5)) growDescBody20
def growAfterFuel20 : Expr := .letE (.call 9492 [.var 2,.var 3,.var 4,.var 5,.var 6]) growAfterSelect20
def growAfterExit20 : Expr := .ite (.var 0) (.pair (.lit 1) (.var 4))
  (.ite (.bin .eq (.var 7) (.lit 0)) (.pair (.lit 1) (.var 4)) growAfterFuel20)
def growAfterReject20 : Expr := .ite (.var 0) (.pair (.lit 0) (.var 3))
  (.letE (.call 9480 [.var 2,.var 3,.var 5]) growAfterExit20)
def growBody20 : Expr := .letE (.call 12 [.var 2,.var 4]) growAfterReject20

def growFactor20 (P : Program) (n : Nat) : Nat := rejectFactor20 P n+exitTime20 P n+selectFactor20 P n+
  (P.length+1)+2*Arithmetic.scalarCeiling (n+3)+10*P.length+3000

structure GrowCode20 (P : Program) : Prop where
  select : SelectCode20 P
  rules : PreservesLookup20 rulesProgram15 P
  h10 : lookup P 10=some emptyAtBody
  h11 : lookup P 11=some emptyScanBody
  h12 : lookup P 12=some rejectBody
  h14 : lookup P 14=some muScanBody
  h15 : lookup P 15=some muBody
  h17 : lookup P 17=some childBody
  h39 : lookup P 39=some shortChildBody15
  h9480 : lookup P 9480=some exitBody20
  h9492 : lookup P 9492=some selectBody20
  h9493 : lookup P 9493=some growBody20

theorem child_frames20 {n : Nat} (G : EGraph n) (initial current : State n) (v : Fin n) (c : Color)
    (length:current.length≤3*n) (restricted:Restricts (sem current) (sem initial)) :
    ((shortChild19 G current v c).1.length≤3*n ∧ Restricts (sem (shortChild19 G current v c).1) (sem initial)) ∧
    ((longChild19 G current v c).1.length≤3*n ∧ Restricts (sem (longChild19 G current v c).1) (sem initial)) := by
  rw [short_child_value19,long_child_value19]
  exact ⟨⟨(Solver18.short_child_length18 G current v c).trans length,fun u a h=>restricted u a (short_restricts G current v c u a h)⟩,
    ⟨(Solver18.child_length18 G current v c).trans length,fun u a h=>restricted u a (child_restricts G current v c u a h)⟩⟩

end SmallDiameterColoring.D3C65.SamplingRAM20
