import SmallDiameterColoring.C65OrdinaryControlArticle20
import SmallDiameterColoring.C65OrdinaryControlRuntimeCosts20
import SmallDiameterColoring.C65GlobalBound18

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SIM14.Family15 Solver18 Ordinary19 SamplingRAM20
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def articleLocalBase20 : Nat :=100000000+rejectCoefficient20+204+1000000000000000000000000+1000000

def articleLocalCoefficient20 : Nat :=articleLocalBase20*(articleControlProgram20.length+1)^2

def articleSolveCoefficient20 : Nat :=(articleControlProgram20.length+1)*runtimeCoefficient20*(ordinaryControlProgram20.length+1)^2

def articleRuntimeCoefficient20 : Nat :=articleLocalCoefficient20+articleSolveCoefficient20+1

private theorem article_group_three20 (a b c : Nat) :a*b*c=a*(b*c):=by ring
private theorem article_group_four20 (a b c d : Nat) :(a*(b*c))*d=(a*b)*(c*d):=by ring
private theorem article_transport_group20 (a b c X Y : Nat) :a*((b*c)*(X*Y))=(a*b*c)*X*Y:=by ring
private theorem article_sum_five20 (a b c d e X A B C D E : Nat)
    (ha:A≤a*X) (hb:B≤b*X) (hc:C≤c*X) (hd:D≤d*X) (he:E≤e*X) :
    A+B+C+D+E≤(a+b+c+d+e)*X:=by nlinarith
private theorem article_combine20 (a b X Y L U : Nat) (hl:L≤a*X) (hu:U≤b*X*Y) (hy:1≤Y) :
    L+U≤(a+b+1)*X*Y:=by
  have paid:=Nat.mul_le_mul_left (a*X) hy
  simp only [Nat.mul_one] at paid
  nlinarith
private theorem article_combine_at20 (a b K X Y L U : Nat) (hk:a+b+1≤K)
    (hl:L≤a*X) (hu:U≤b*X*Y) (hy:1≤Y) :L+U≤K*X*Y:=by
  have raw:=article_combine20 a b X Y L U hl hu hy
  exact raw.trans (Nat.mul_le_mul_right Y (Nat.mul_le_mul_right X hk))
private theorem article_zero_left20 (L R : Nat) (h:L+0≤R) :L≤R:=by
  simpa only [Nat.add_zero] using h
private theorem article_local_order20 (A B C D E F : Nat) :A+B+C+D+E+F=A+B+(C+D)+E+F:=by omega
private theorem article_drop_zero20 (A B C D E : Nat) :A+B+C≤A+B+C+D+E:=by omega
private theorem article_price_order20 (A B C D E F : Nat) :A+B+C+(D+E+F)=(A+B+C+D+E)+F:=by omega

theorem measure_time_physical20 (P : Program) (n N : Nat) (hn:n≤N) :
    muTime P n≤1000000000000000000000000*(P.length+1)*(N+100)^12 :=by
  have reserve:muTime P n≤forestFactor20 P n:=by
    unfold forestFactor20 phaseFactor20 growFactor20 exitTime20 loopFactor
    omega
  exact reserve.trans (forest_factor_physical20 P n N hn)

theorem scalar_ceiling_physical20 (P : Program) (N : Nat) :
    scalarCeiling (N+3)≤1000000*(P.length+1)*(N+100)^3 :=by
  unfold scalarCeiling
  generalize P.length=K
  ring_nf
  omega

theorem initial_size_nonincrease20 {n : Nat} (G : EGraph n) (s : State n) :
    inputSize18 (initialProblem20 G s)≤ inputSize18 ⟨n,G,s⟩ :=by
  have length:=(saturate_spec G s).2.2.1
  change n+G.edges.length+(saturate G s).length+1≤n+G.edges.length+s.length+1
  omega

theorem article_local_reserve20 {n : Nat} (G : EGraph n) (s : State n) :
    propagationFee20 articleControlProgram20 n+rejectFee20 articleControlProgram20 (initialProblem20 G s)+
      4*articleControlProgram20.length+200+muTime articleControlProgram20 n+
      scalarCost .add (initialProblem20 G s).measure 1≤
    articleLocalCoefficient20*(inputSize18 ⟨n,G,s⟩+100)^170 :=by
  let P:=articleControlProgram20
  let p:=initialProblem20 G s
  let N:=inputSize18 (Problem18.mk n G s)
  have hn:n≤N:=by change n≤n+G.edges.length+s.length+1;omega
  have hl:p.state.length≤3*N:=by
    have length:=(saturate_spec G s).2.2.1
    change (saturate G s).length≤3*(n+G.edges.length+s.length+1)
    omega
  have measure:p.measure≤N:=(D2.mu_le_vertices p.state).trans hn
  have prop:propagationFee20 P n≤100000000*(P.length+1)*(N+100)^10:=by
    unfold propagationFee20
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 10)
  have rejected:=reject_fee_polynomial20 P p N hn hl
  have measured:=measure_time_physical20 P n N hn
  have add:scalarCost .add p.measure 1≤1000000*(P.length+1)*(N+100)^3:=by
    have raw:scalarCost .add p.measure 1≤scalarCeiling (N+3):=by
      apply scalarCost_bound <;> (try simp only [evalOp]) <;> omega
    exact raw.trans (scalar_ceiling_physical20 P N)
  have overhead:4*P.length+200≤204*(P.length+1)*(N+100)^0:=by simp only [pow_zero,Nat.mul_one];omega
  have pp:=promote_runtime_scale20 P N 10 _ _ (by decide) prop
  have rr:=promote_runtime_scale20 P N 18 _ _ (by decide) rejected
  have oo:=promote_runtime_scale20 P N 0 _ _ (by decide) overhead
  have mm:=promote_runtime_scale20 P N 12 _ _ (by decide) measured
  have aa:=promote_runtime_scale20 P N 3 _ _ (by decide) add
  have total:=article_sum_five20 _ _ _ _ _ _ _ _ _ _ _ pp rr oo mm aa
  have grouped:articleLocalBase20*runtimeScale20 P N=articleLocalCoefficient20*(N+100)^170:=by
    exact (article_group_three20 articleLocalBase20 ((P.length+1)^2) ((N+100)^170)).symm
  apply (le_of_eq ?_).trans (total.trans (le_of_eq grouped))
  exact article_local_order20 _ _ _ _ _ _

theorem article_price_full_events20 {n : Nat} (G : EGraph n) (s : State n)
    (hs:s.length≤3*n) (he:G.edges.length≤n*n) (diameter:DiameterAtMostThree (simpleOf G)) :
    articlePrice20 G s≤articleRuntimeCoefficient20*(inputSize18 ⟨n,G,s⟩+100)^170*(articleEvents18 G s+1)^4 :=by
  let P:=articleControlProgram20
  let p:=initialProblem20 G s
  let N:=inputSize18 (Problem18.mk n G s)
  let X:=(N+100)^170
  let Y:=(articleEvents18 G s+1)^4
  let L:=propagationFee20 P n+rejectFee20 P p+4*P.length+200+muTime P n+scalarCost .add p.measure 1
  have localPaid:L≤articleLocalCoefficient20*X:=article_local_reserve20 G s
  have positive:1≤Y:=Nat.one_le_pow _ _ (Nat.succ_le_succ (Nat.zero_le _))
  by_cases hr:reject p.state=true
  · have price:articlePrice20 G s=propagationFee20 P n+rejectFee20 P p+4*P.length+200:=by
      simp only [articlePrice20,hr,ite_true,Nat.add_zero,p,P]
    have before:articlePrice20 G s≤L:=(le_of_eq price).trans (article_drop_zero20 _ _ _ _ _)
    have combined:=article_combine_at20 articleLocalCoefficient20 articleSolveCoefficient20 articleRuntimeCoefficient20
      ((inputSize18 (Problem18.mk n G s)+100)^170) ((articleEvents18 G s+1)^4) L 0
      (by unfold articleRuntimeCoefficient20;exact Nat.le_refl _) localPaid (Nat.zero_le _) positive
    exact before.trans (article_zero_left20 L _ combined)
  have hr0:reject p.state=false:=Bool.eq_false_iff.mpr hr
  have admissible:Admissible18 p:=⟨diameter,(saturate_spec G s).1,hr0⟩
  have canonical:Canonical19 p:=⟨(saturate_spec G s).2.2.1.trans hs,he⟩
  have global:=solve_price_global_bound20 admissible canonical ordinaryControlProgram20 (Reachable18.root (initial:=p))
  have sizeBound:=initial_size_nonincrease20 G s
  have workBound:eventWork18 (p.measure+1) p≤articleEvents18 G s+1:=by
    change eventWork18 (p.measure+1) p≤1+eventWork18 (p.measure+1) p+1
    omega
  have sizeCap:inputSize18 p+100≤N+100:=Nat.add_le_add_right sizeBound 100
  have products:(inputSize18 p+100)^170*(eventWork18 (p.measure+1) p)^4≤(N+100)^170*Y:=
    Nat.mul_le_mul (Nat.pow_le_pow_left sizeCap 170) (Nat.pow_le_pow_left workBound 4)
  have grouped:=global.trans (le_of_eq (article_group_four20 runtimeCoefficient20
    ((ordinaryControlProgram20.length+1)^2) ((inputSize18 p+100)^170) ((eventWork18 (p.measure+1) p)^4)))
  have upper:=grouped.trans (Nat.mul_le_mul_left (runtimeCoefficient20*(ordinaryControlProgram20.length+1)^2) products)
  have transported:=Nat.mul_le_mul_left (P.length+1) upper
  have main:(P.length+1)*solvePrice20 ordinaryControlProgram20 (nodeTariff20 ordinaryControlProgram20) (p.measure+1) p≤
      articleSolveCoefficient20*X*Y :=
    transported.trans (le_of_eq (article_transport_group20 (P.length+1) runtimeCoefficient20
      ((ordinaryControlProgram20.length+1)^2) ((N+100)^170) Y))
  have combined:=article_combine_at20 articleLocalCoefficient20 articleSolveCoefficient20 articleRuntimeCoefficient20
    ((inputSize18 (Problem18.mk n G s)+100)^170) ((articleEvents18 G s+1)^4) L
    ((P.length+1)*solvePrice20 ordinaryControlProgram20 (nodeTariff20 ordinaryControlProgram20) (p.measure+1) p)
    (by unfold articleRuntimeCoefficient20;exact Nat.le_refl _) localPaid main positive
  have price:articlePrice20 G s=L+(P.length+1)*
      solvePrice20 ordinaryControlProgram20 (nodeTariff20 ordinaryControlProgram20) (p.measure+1) p:=by
    have denied:¬reject p.state=true:=fun h=>Bool.noConfusion (hr0.symm.trans h)
    have picked:(if reject p.state then 0 else muTime P n+scalarCost .add p.measure 1+
        (P.length+1)*solvePrice20 ordinaryControlProgram20 (nodeTariff20 ordinaryControlProgram20) (p.measure+1) p)=
      muTime P n+scalarCost .add p.measure 1+
        (P.length+1)*solvePrice20 ordinaryControlProgram20 (nodeTariff20 ordinaryControlProgram20) (p.measure+1) p:=if_neg denied
    have replaced:=congrArg (fun z=>propagationFee20 P n+rejectFee20 P p+4*P.length+200+z) picked
    apply replaced.trans
    exact article_price_order20 (propagationFee20 P n+rejectFee20 P p) (4*P.length) 200
      (muTime P n) (scalarCost .add p.measure 1)
      ((P.length+1)*solvePrice20 ordinaryControlProgram20 (nodeTariff20 ordinaryControlProgram20) (p.measure+1) p)
  exact (le_of_eq price).trans combined

end SmallDiameterColoring.D3C65.OrdinaryControl20
