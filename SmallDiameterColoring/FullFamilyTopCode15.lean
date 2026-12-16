import SmallDiameterColoring.ParameterUniform15
import SmallDiameterColoring.LeafPrograms15
import SmallDiameterColoring.SeedProducts15

namespace SmallDiameterColoring.SIM14.Family15
open Arithmetic Parameters Propagation

def ceilExpr15 (numerator denominator : Expr) : Expr :=
  .bin .div (.bin .sub (.bin .add numerator denominator) (.lit 1)) denominator

-- [edges,state,p,n]. Body297 performs ALL roots/targets and seed attempts.
-- This definition alone is a candidate until the prepared-body proof is
-- composed and every table lookup is discharged in the final program.
def fullFamilyBody15 : Expr :=
  .letE (.call 193 [.var 1,.var 3])
    (.letE (.call 15 [.var 2,.var 4])
      (.letE (.call 107 [.var 0])
        (.letE (.call 106 [.var 1])
          (.letE (.call 286 [.var 6])
            (.letE (ceilExpr15 (.bin .mul (.bin .mul (.var 7) (.lit 4096)) (.var 1)) (.var 3))
              (.letE (ceilExpr15 (.bin .mul (.bin .mul (.var 8) (.lit 4096)) (.var 3)) (.var 4))
                (.call 297 [.var 7,.var 8,.var 6,.var 4,.var 3,.var 9,.var 2,.var 1,.var 0,.var 10])))))))

def cutScalar15 (p r m : Nat) : Nat :=
  scalarCost .mul p 4096+scalarCost .mul (p*4096) r+
    scalarCost .add (p*4096*r) m+scalarCost .sub (p*4096*r+m) 1+
    scalarCost .div (p*4096*r+m-1) m

theorem ceil_vars_execution15 (code : Program) (env : List Value) (i j k p r m : Nat)
    (hp : env[i]?=some (.nat p)) (hr : env[j]?=some (.nat r)) (hm : env[k]?=some (.nat m)) :
    Eval code env (ceilExpr15 (.bin .mul (.bin .mul (.var i) (.lit 4096)) (.var j)) (.var k))
      (.nat (Sampling.ceilDiv (p*4096*r) m)) (i+j+2*k+20+cutScalar15 p r m) := by
  have hs : (4096 : Nat).size=13 := by simpa using Nat.size_pow (n := 12)
  have e1 := Eval.bin BinOp.mul (Eval.var (p := code) hp) (Eval.lit env 4096)
  have e2 := Eval.bin BinOp.mul e1 (Eval.var (p := code) hr)
  have e3 := Eval.bin BinOp.add e2 (Eval.var (p := code) hm)
  have e4 := Eval.bin BinOp.sub e3 (Eval.lit env 1)
  have e5 := Eval.bin BinOp.div e4 (Eval.var (p := code) hm)
  convert e5 using 1 <;> (try simp only [ceilExpr15,Sampling.ceilDiv,evalOp,hs,Nat.size_one,cutScalar15]) <;> ring

def samplingArithmeticCap15 (n p : Nat) : Nat := 4096*(p+1)*(n+1)^2+n+4096

theorem cutScalar_bound15 (n p r m : Nat) (hr : r≤n^2) (hm : m≤n) :
    cutScalar15 p r m≤5*scalarCeiling (samplingArithmeticCap15 n p) := by
  let V := samplingArithmeticCap15 n p
  have hn : 1≤(n+1)^2 := by simpa using Nat.pow_le_pow_left (show 1≤n+1 by omega) 2
  have hcore := Nat.mul_le_mul_left (4096*(p+1)) hn
  have hN := Nat.mul_le_mul_right ((n+1)^2) (show 1≤4096*(p+1) by omega)
  have hpV : p≤V := by dsimp [V,samplingArithmeticCap15]; nlinarith
  have h4096 : 4096≤V := by dsimp [V,samplingArithmeticCap15]; omega
  have hrV : r≤V := by dsimp [V,samplingArithmeticCap15]; nlinarith
  have hmV : m≤V := by dsimp [V,samplingArithmeticCap15]; omega
  have hm1 : p*4096≤V := by dsimp [V,samplingArithmeticCap15]; nlinarith
  have hprod : p*4096*r≤4096*(p+1)*(n+1)^2 := by
    have hx := Nat.mul_le_mul (show p≤p+1 by omega) (show r≤(n+1)^2 by nlinarith)
    nlinarith
  have hsum : p*4096*r+m≤V := by dsimp [V,samplingArithmeticCap15]; omega
  have hsub : p*4096*r+m-1≤V := by omega
  have hdiv : (p*4096*r+m-1)/m≤V := (Nat.div_le_self _ _).trans hsub
  have a := scalarCost_bound .mul p 4096 (V+2) (by omega) (by omega) (by simp only [evalOp]; omega)
  have b := scalarCost_bound .mul (p*4096) r (V+2) (by omega) (by omega) (by simp only [evalOp]; omega)
  have c := scalarCost_bound .add (p*4096*r) m (V+2) (by omega) (by omega) (by simp only [evalOp]; omega)
  have d := scalarCost_bound .sub (p*4096*r+m) 1 (V+2) (by omega) (by omega) (by simp only [evalOp]; omega)
  have e := scalarCost_bound .div (p*4096*r+m-1) m (V+2) (by omega) (by omega) (by simp only [evalOp]; omega)
  change cutScalar15 p r m≤5*scalarCeiling V
  unfold cutScalar15 scalarCeiling
  omega

end SmallDiameterColoring.SIM14.Family15
