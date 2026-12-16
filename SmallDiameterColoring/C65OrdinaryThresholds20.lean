import SmallDiameterColoring.C65OrdinaryParameters20
import SmallDiameterColoring.C65SamplingPrime19

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec Parameters18 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Parameters
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem number_bin_run20 (P : Program) (env : List Value) (op : BinOp) (a b : Expr)
    (x y A B : Nat) (ha : BoundedRun P env a (.nat x) A) (hb : BoundedRun P env b (.nat y) B) :
    BoundedRun P env (.bin op a b) (.nat (evalOp op x y)) (A+B+scalarCost op x y) := by
  obtain ⟨ta,ea,ba⟩ := ha
  obtain ⟨tb,eb,bb⟩ := hb
  exact ⟨_,Eval.bin op ea eb,by omega⟩

theorem number_call_run20 (P : Program) (env : List Value) (label : Nat) (body a : Expr)
    (x y A B : Nat) (code : lookup P label=some body)
    (ha : BoundedRun P env a (.nat x) A) (hb : BoundedRun P [.nat x] body (.nat y) B) :
    BoundedRun P env (.call label [a]) (.nat y) (A+B+P.length+3) := by
  obtain ⟨ta,ea,ba⟩ := ha
  obtain ⟨tb,eb,bb⟩ := hb
  exact ⟨_,Eval.call (Evals.cons ea (Evals.nil env)) code eb,by omega⟩

def ellExpr20 : Expr := .bin .add (.call 104 [.bin .add (.var 0) (.lit 2)]) (.lit 1)
def ellTime20 (P : Program) (m : Nat) : Nat :=
  1+(2:Nat).size+1+scalarCost .add m 2+logTime P (m+2)+P.length+3+
    (1:Nat).size+1+scalarCost .add (Nat.log2 (m+2)) 1

theorem ell_execution20 (P : Program) (code : lookup P 104=some logBody) (m : Nat) :
    BoundedRun P [.nat m] ellExpr20 (.nat (ell18 m)) (ellTime20 P m) := by
  have lit2 : BoundedRun P [Value.nat m] (.lit 2) (.nat 2) ((2:Nat).size+1) := ⟨_,Eval.lit _ _,by omega⟩
  have input : BoundedRun P [Value.nat m] (.var 0) (.nat m) 1 := ⟨_,Eval.var rfl,by omega⟩
  have sum := number_bin_run20 P _ .add _ _ _ _ _ _ input lit2
  have logRun : BoundedRun P [Value.nat (m+2)] logBody (.nat (Nat.log2 (m+2))) (logTime P (m+2)) :=
    ⟨_,log_body_execution P code (m+2),by omega⟩
  have call := number_call_run20 P _ 104 logBody _ _ _ _ _ code sum logRun
  have one : BoundedRun P [Value.nat m] (.lit 1) (.nat 1) ((1:Nat).size+1) := ⟨_,Eval.lit _ _,by omega⟩
  convert number_bin_run20 P _ .add _ _ _ _ _ _ call one using 1

def qExpr20 : Expr := .bin .mul (.lit 32)
  (.bin .add (.call 9334 [.bin .mul (.var 0) ellExpr20]) (.lit 1))
def qTime20 (P : Program) (m : Nat) : Nat :=
  (32:Nat).size+1+(1+ellTime20 P m+scalarCost .mul m (ell18 m)+
    (sqrtLoopTime20 P (m*ell18 m) (m*ell18 m)+P.length+6)+P.length+3+
    (1:Nat).size+1+scalarCost .add (Nat.sqrt (m*ell18 m)) 1)+
    scalarCost .mul 32 (Nat.sqrt (m*ell18 m)+1)

theorem q_execution20 (P : Program) (logCode : lookup P 104=some logBody)
    (sqrtCode : lookup P 9333=some sqrtLoopBody20) (sqrtEntry : lookup P 9334=some sqrtBody20) (m : Nat) :
    BoundedRun P [.nat m] qExpr20 (.nat (q18 m)) (qTime20 P m) := by
  have input : BoundedRun P [Value.nat m] (.var 0) (.nat m) 1 := ⟨_,Eval.var rfl,by omega⟩
  have term := number_bin_run20 P _ .mul _ _ _ _ _ _ input (ell_execution20 P logCode m)
  have root : BoundedRun P [Value.nat (m*ell18 m)] sqrtBody20 (.nat (Nat.sqrt (m*ell18 m)))
      (sqrtLoopTime20 P (m*ell18 m) (m*ell18 m)+P.length+6) := ⟨_,sqrt_execution20 P sqrtCode _,by omega⟩
  have call := number_call_run20 P _ 9334 sqrtBody20 _ _ _ _ _ sqrtEntry term root
  have one : BoundedRun P [Value.nat m] (.lit 1) (.nat 1) ((1:Nat).size+1) := ⟨_,Eval.lit _ _,by omega⟩
  have sum := number_bin_run20 P _ .add _ _ _ _ _ _ call one
  have thirty : BoundedRun P [Value.nat m] (.lit 32) (.nat 32) ((32:Nat).size+1) := ⟨_,Eval.lit _ _,by omega⟩
  convert number_bin_run20 P _ .mul _ _ _ _ _ _ thirty sum using 1

def ceilExpr20 (a b : Expr) : Expr := .bin .div (.bin .sub (.bin .add a b) (.lit 1)) b
def ceilTime20 (A B x y : Nat) : Nat :=
  A+B+scalarCost .add x y+(1:Nat).size+1+scalarCost .sub (x+y) 1+B+scalarCost .div (x+y-1) y

theorem ceil_execution20 (P : Program) (env : List Value) (a b : Expr) (x y A B : Nat)
    (ha : BoundedRun P env a (.nat x) A) (hb : BoundedRun P env b (.nat y) B) :
    BoundedRun P env (ceilExpr20 a b) (.nat (x ⌈/⌉ y)) (ceilTime20 A B x y) := by
  have add := number_bin_run20 P env .add a b x y A B ha hb
  have one : BoundedRun P env (.lit 1) (.nat 1) ((1:Nat).size+1) := ⟨_,Eval.lit _ _,by omega⟩
  have sub := number_bin_run20 P env .sub _ _ _ _ _ _ add one
  convert number_bin_run20 P env .div _ _ _ _ _ _ sub hb using 1

def deltaExpr20 : Expr := ceilExpr20 (.var 0) qExpr20
def longExpr20 : Expr := ceilExpr20 (.bin .mul (.var 0) ellExpr20) qExpr20
def deltaTime20 (P : Program) (m : Nat) : Nat := ceilTime20 1 (qTime20 P m) m (q18 m)
def longTime20 (P : Program) (m : Nat) : Nat :=
  ceilTime20 (1+ellTime20 P m+scalarCost .mul m (ell18 m)) (qTime20 P m) (m*ell18 m) (q18 m)

theorem delta_execution20 (P : Program) (logCode : lookup P 104=some logBody)
    (sqrtCode : lookup P 9333=some sqrtLoopBody20) (sqrtEntry : lookup P 9334=some sqrtBody20) (m : Nat) :
    BoundedRun P [.nat m] deltaExpr20 (.nat (delta18 m)) (deltaTime20 P m) := by
  have input : BoundedRun P [Value.nat m] (.var 0) (.nat m) 1 := ⟨_,Eval.var rfl,by omega⟩
  exact ceil_execution20 P _ _ _ _ _ _ _ input (q_execution20 P logCode sqrtCode sqrtEntry m)

theorem long_execution20 (P : Program) (logCode : lookup P 104=some logBody)
    (sqrtCode : lookup P 9333=some sqrtLoopBody20) (sqrtEntry : lookup P 9334=some sqrtBody20) (m : Nat) :
    BoundedRun P [.nat m] longExpr20 (.nat (longThreshold18 m)) (longTime20 P m) := by
  have input : BoundedRun P [Value.nat m] (.var 0) (.nat m) 1 := ⟨_,Eval.var rfl,by omega⟩
  have product := number_bin_run20 P _ .mul _ _ _ _ _ _ input (ell_execution20 P logCode m)
  exact ceil_execution20 P _ _ _ _ _ _ _ product (q_execution20 P logCode sqrtCode sqrtEntry m)

end SmallDiameterColoring.D3C65.Ordinary20
