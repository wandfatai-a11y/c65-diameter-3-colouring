import SmallDiameterColoring.C65SamplingRows20

namespace SmallDiameterColoring.D3C65.SamplingRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Family15 SamplingCost19
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def factorialBody20 : Expr := .ite (.bin .eq (.var 0) (.lit 0)) (.lit 1)
  (.letE (.bin .sub (.var 0) (.lit 1))
    (.letE (.call 9420 [.var 0]) (.bin .mul (.var 2) (.var 0))))

def factorialFactor20 (P : Program) : Nat := P.length+50

theorem factorial_eval20 (P : Program) (code:lookup P 9420=some factorialBody20) (n : Nat) :
    BoundedRun P [.nat n] factorialBody20 (.nat (factorialC19 n).1)
      (factorialFactor20 P*(factorialC19 n).2) := by
  induction n with
  | zero =>
    have eq:Eval P [.nat 0] (.bin .eq (.var 0) (.lit 0)) (.nat 1) 11 := by
      simpa [evalOp,scalarCost] using Eval.bin BinOp.eq (Eval.var (p:=P) (env:=[.nat 0]) (i:=0) rfl) (Eval.lit _ 0)
    refine ⟨15,?_,by simp only [factorialC19,factorialFactor20];omega⟩
    simpa [factorialBody20,factorialC19,Nat.size_one] using Eval.ite_pos
      (no:=.letE (.bin .sub (.var 0) (.lit 1)) (.letE (.call 9420 [.var 0]) (.bin .mul (.var 2) (.var 0))))
      (by decide:(1:Nat)≠0) eq (Eval.lit _ 1)
  | succ k ih =>
    obtain ⟨tr,hr,hR⟩:=ih
    let env0:=[Value.nat (k+1)]
    let env1:=Value.nat k::env0
    let env2:=Value.nat (factorialC19 k).1::env1
    have eq:Eval P env0 (.bin .eq (.var 0) (.lit 0)) (.nat 0) (2+scalarCost .eq (k+1) 0) := by
      simpa [env0,evalOp] using Eval.bin BinOp.eq (Eval.var (p:=P) (env:=env0) (i:=0) rfl) (Eval.lit _ 0)
    have pred:Eval P env0 (.bin .sub (.var 0) (.lit 1)) (.nat k) (3+scalarCost .sub (k+1) 1) := by
      simpa [env0,evalOp,Nat.size_one] using Eval.bin BinOp.sub (Eval.var (p:=P) (env:=env0) (i:=0) rfl) (Eval.lit _ 1)
    have args:Evals P env1 [.var 0] [.nat k] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
    have recurse:=Eval.call args code hr
    have product:=Eval.bin BinOp.mul (Eval.var (p:=P) (env:=env2) (i:=2) rfl) (Eval.var (p:=P) (env:=env2) (i:=0) rfl)
    refine ⟨(2+scalarCost .eq (k+1) 0)+((3+scalarCost .sub (k+1) 1)+
      ((3+tr+P.length+1)+(4+scalarCost .mul (k+1) (factorialC19 k).1)+1)+1)+1,?_,?_⟩
    · simpa only [factorialBody20,factorialC19,natOp19,evalOp,env0,env1,env2] using
        Eval.ite_zero (yes:=.lit 1) eq (Eval.letE pred (Eval.letE recurse product))
    · simp only [factorialC19,natOp19]
      unfold factorialFactor20 at *
      nlinarith

def arithmeticEntries20 : Program := [(9420,factorialBody20)]
def arithmeticProgram20 : Program := rowProgram20++arithmeticEntries20

theorem factorial_closed_eval20 (n : Nat) : BoundedRun arithmeticProgram20 [.nat n] factorialBody20
    (.nat (factorialC19 n).1) (factorialFactor20 arithmeticProgram20*(factorialC19 n).2) :=
  factorial_eval20 arithmeticProgram20 rfl n

end SmallDiameterColoring.D3C65.SamplingRAM20
