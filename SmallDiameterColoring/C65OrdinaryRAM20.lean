import SmallDiameterColoring.C65OrdinaryControlArticle20
import SmallDiameterColoring.C65InputBounds20
import SmallDiameterColoring.C65GlobalBound18
import SmallDiameterColoring.HeapMachineTheorem14

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec D3 Solver18 Ordinary19 SIM14 SIM14.Propagation CommonMemory14
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

/-- The code is fixed independently of the input and the event observer. -/
def articleRAMWidth20 : Nat := Code.codeWidth articleControlProgram20 articleControlBody20
def articleInputWeightBound20 (S : Nat) : Nat := 10*(S+10)^2

def articleRAMPriceBudget20 (S T : Nat) : Nat :=
  let W := articleInputWeightBound20 S
  W*(1024*(W+4)^5+W+11)+HeapControl14.machineCoefficient14*
    (W*(2*W+5)+1+T+articleRAMWidth20+20)^30

/-- Complete paid initialization followed by the actual halting execution of the
closed article procedure. T is its proved Eval tariff, not a machine input. -/
theorem article_initialized_RAM_price20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (diameter : DiameterAtMostThree (simpleOf G)) :
    let input := graphInputValue15 G s
    let initial := initialize15 [] input
    ∃finalHeap out charge,
      InputBuild15 [] input initial.memory initial.root initial.cost ∧
      HeapControl14.Runs articleControlProgram20 articleRAMWidth20 charge
        ⟨initial.memory,.eval initial.root articleControlBody20,[]⟩ ⟨finalHeap,.ret out,[]⟩ ∧
      HeapControl14.DataRuns articleControlProgram20
        ⟨initial.memory,.eval initial.root articleControlBody20,[]⟩ ⟨finalHeap,.ret out,[]⟩ ∧
      HeapControl14.dataStep articleControlProgram20 ⟨finalHeap,.ret out,[]⟩=none ∧
      Represents finalHeap out (answerVal20 (articleSolve18 G s)) ∧
      (∀q w,Represents initial.memory q w→Represents finalHeap q w) ∧
      finalHeap.length≤ initial.memory.length+articlePrice20 G s ∧
      out.size≤(initial.memory.length+articlePrice20 G s).size ∧
      (heapWord finalHeap).length≤6*((bits initial.memory+articlePrice20 G s)*
        (2*(bits initial.memory+articlePrice20 G s)+3)+1) ∧
      initial.cost+charge≤articleRAMPriceBudget20 (inputSize18 ⟨n,G,s⟩) (articlePrice20 G s) := by
  let input := graphInputValue15 G s
  let initial := initialize15 [] input
  let S := inputSize18 ⟨n,G,s⟩
  let W := articleInputWeightBound20 S
  have weight : inputWeight15 input≤W := InputBounds20.graph_input_weight_size20 ⟨n,G,s⟩
  obtain ⟨build,rep,load,bitsBound⟩ := bounded_input_initialization15 input W weight
  have env : EnvRoot initial.memory [edgesVal G,stateVal s,.nat n] initial.root := rep
  obtain ⟨t,ev,tariff⟩ := article_control_closed_execution20 G s hs he diameter
  obtain ⟨h',out,charge,run,data,halt,rout,live,hlen,addr,word,paid⟩ :=
    HeapControl14.eval_pointer_execution ev initial.memory initial.root env
  refine ⟨h',out,charge,build,run,data,halt,rout,live,?_,?_,?_,?_⟩
  · exact hlen.trans (Nat.add_le_add_left tariff _)
  · exact addr.trans (Nat.size_le_size (Nat.add_le_add_left tariff _))
  · have bound : bits initial.memory+t≤bits initial.memory+articlePrice20 G s := Nat.add_le_add_left tariff _
    exact word.trans (Nat.mul_le_mul_left 6 (Nat.add_le_add_right
      (Nat.mul_le_mul bound (by omega : 2*(bits initial.memory+t)+3≤2*(bits initial.memory+articlePrice20 G s)+3)) 1))
  · have argument : bits initial.memory+t+articleRAMWidth20+20≤
        W*(2*W+5)+1+articlePrice20 G s+articleRAMWidth20+20 := by
      change bits initial.memory≤W*(2*W+5)+1 at bitsBound
      omega
    have machine := paid.trans (Nat.mul_le_mul_left HeapControl14.machineCoefficient14 (Nat.pow_le_pow_left argument 30))
    exact (Nat.add_le_add load machine)


/-- Actual total charge, including the loader, for the fixed ordinary RAM program. -/
def ArticleRAMExecution20 {n : Nat} (G : EGraph n) (s : State n) (ticks : Nat) : Prop :=
  let input := graphInputValue15 G s
  let initial := initialize15 [] input
  ∃finalHeap out charge,
    InputBuild15 [] input initial.memory initial.root initial.cost ∧
    HeapControl14.Runs articleControlProgram20 articleRAMWidth20 charge
      ⟨initial.memory,.eval initial.root articleControlBody20,[]⟩ ⟨finalHeap,.ret out,[]⟩ ∧
    HeapControl14.DataRuns articleControlProgram20
      ⟨initial.memory,.eval initial.root articleControlBody20,[]⟩ ⟨finalHeap,.ret out,[]⟩ ∧
    HeapControl14.dataStep articleControlProgram20 ⟨finalHeap,.ret out,[]⟩=none ∧
    Represents finalHeap out (answerVal20 (articleSolve18 G s)) ∧ ticks=initial.cost+charge

theorem article_ram_execution_price20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n)
    (diameter : DiameterAtMostThree (simpleOf G)) :
    ∃ticks,ArticleRAMExecution20 G s ticks ∧
      ticks≤articleRAMPriceBudget20 (inputSize18 ⟨n,G,s⟩) (articlePrice20 G s) := by
  obtain ⟨h',out,charge,build,run,data,halt,rout,_,_,_,_,paid⟩ := article_initialized_RAM_price20 G s hs he diameter
  refine ⟨(initialize15 [] (graphInputValue15 G s)).cost+charge,?_,paid⟩
  exact ⟨h',out,charge,build,run,data,halt,rout,rfl⟩


private theorem ram_bits_product20 (z : Nat) : (10*z^2)*(25*z^2)=250*z^4 := by ring
private theorem ram_loader_power20 (z : Nat) : (14*z^2)^5=14^5*z^10 := by rw [Nat.mul_pow,←Nat.pow_mul]
private theorem ram_loader_algebra20 (z : Nat) :
    (10*z^2)*(1024*(14^5*z^10)+21*z^2)=(10*1024*14^5)*z^12+210*z^4 := by ring
private theorem ram_argument_sum20 (A B C : Nat) :
    (251*A+C*A)+(B+20)*A=(C+B+271)*A := by ring
private theorem ram_runtime_power20 (D z e : Nat) :
    (D*(z^170*e^4))^30=D^30*(z^5100*e^120) := by
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
private theorem ram_four_product20 (M D X Y : Nat) : M*(D*(X*Y))=(M*D)*X*Y := by ring
private theorem ram_sum_products20 (A B X Y : Nat) : A*X*Y+B*X*Y=(A+B)*X*Y := by ring

/-- Fixed-degree polynomial conversion. The weight bound is discharged from the
physical input representation, and no event count is supplied to the machine. -/
private theorem ram_loader_full_envelope20 (W S E C B M : Nat) (weight : W≤10*(S+10)^2) :
    W*(1024*(W+4)^5+W+11)+M*(W*(2*W+5)+1+C*(S+100)^170*(E+1)^4+B+20)^30≤
      (10000000000+M*(C+B+300)^30)*(S+100)^5100*(E+1)^120 := by
  let Z := S+100
  let H := (E+1)^4
  let A := Z^170*H
  have zpos : 1≤Z := by dsimp [Z];omega
  have z2 : 1≤Z^2 := Nat.one_le_pow _ _ zpos
  have z4 : 1≤Z^4 := Nat.one_le_pow _ _ zpos
  have hpos : 1≤H := Nat.one_le_pow 4 (E+1) (Nat.succ_le_succ (Nat.zero_le E))
  have apos : 1≤A := Nat.mul_le_mul (Nat.one_le_pow _ _ zpos) hpos
  have epos : 1≤(E+1)^120 := Nat.one_le_pow _ _ (Nat.succ_le_succ (Nat.zero_le E))
  have wcap : W≤10*Z^2 := weight.trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by dsimp [Z];omega) 2))
  have w4 : W+4≤14*Z^2 := by omega
  have w11 : W+11≤21*Z^2 := by omega
  have loadPow : (W+4)^5≤14^5*Z^10 :=
    (Nat.pow_le_pow_left w4 5).trans (le_of_eq (ram_loader_power20 Z))
  have loadBase := Nat.mul_le_mul wcap (Nat.add_le_add (Nat.mul_le_mul_left 1024 loadPow) w11)
  rw [ram_loader_algebra20 Z] at loadBase
  have low : Z^4≤Z^12 := Nat.pow_le_pow_right zpos (by decide)
  have load : W*(1024*(W+4)^5+W+11)≤10000000000*Z^12 := by
    apply loadBase.trans
    calc
      _≤(10*1024*14^5)*Z^12+210*Z^12 := Nat.add_le_add_left (Nat.mul_le_mul_left 210 low) _
      _=(10*1024*14^5+210)*Z^12 := (Nat.add_mul _ _ _).symm
      _≤10000000000*Z^12 := Nat.mul_le_mul_right _ (by decide)
  have loadFinal : W*(1024*(W+4)^5+W+11)≤10000000000*Z^5100*(E+1)^120 := by
    apply load.trans
    calc
      _≤10000000000*Z^5100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right zpos (by decide))
      _≤10000000000*Z^5100*(E+1)^120 := Nat.le_mul_of_pos_right _ epos
  have second : 2*W+5≤25*Z^2 := by omega
  have bits : W*(2*W+5)+1≤251*Z^4 := by
    have h := Nat.mul_le_mul wcap second
    rw [ram_bits_product20 Z] at h
    omega
  have bitsA : W*(2*W+5)+1≤251*A := by
    apply bits.trans
    apply (Nat.mul_le_mul_left 251 (Nat.pow_le_pow_right zpos (by decide : 4≤170))).trans
    exact Nat.mul_le_mul_left 251 (Nat.le_mul_of_pos_right _ hpos)
  have width : B+20≤(B+20)*A := Nat.le_mul_of_pos_right _ apos
  have arg : W*(2*W+5)+1+C*(S+100)^170*(E+1)^4+B+20≤(C+B+300)*A := by
    calc
      _=(W*(2*W+5)+1+C*A)+(B+20) := by dsimp only [A,H,Z];rw [Nat.mul_assoc];omega
      _≤(251*A+C*A)+(B+20)*A := Nat.add_le_add (Nat.add_le_add_right bitsA _) width
      _=(C+B+271)*A := ram_argument_sum20 A B C
      _≤(C+B+300)*A := Nat.mul_le_mul_right A (by omega)
  have raised := Nat.mul_le_mul_left M (Nat.pow_le_pow_left arg 30)
  have identity : M*((C+B+300)*A)^30=(M*(C+B+300)^30)*Z^5100*(E+1)^120 :=
    (congrArg (fun x : Nat=>M*x) (ram_runtime_power20 (C+B+300) Z (E+1))).trans
      (ram_four_product20 M ((C+B+300)^30) (Z^5100) ((E+1)^120))
  have machine := raised.trans (le_of_eq identity)
  have whole := Nat.add_le_add loadFinal machine
  exact whole.trans (le_of_eq (ram_sum_products20 _ _ _ _))

def articleRAMCoefficient20 (C : Nat) : Nat :=
  10000000000+HeapControl14.machineCoefficient14*(C+articleRAMWidth20+300)^30

theorem article_ram_price_polynomial20 (S E C : Nat) :
    articleRAMPriceBudget20 S (C*(S+100)^170*(E+1)^4)≤
      articleRAMCoefficient20 C*(S+100)^5100*(E+1)^120 := by
  exact ram_loader_full_envelope20 (articleInputWeightBound20 S) S E C articleRAMWidth20
    HeapControl14.machineCoefficient14 (le_refl _)

theorem article_ram_price_mono20 (S T U : Nat) (h : T≤U) :
    articleRAMPriceBudget20 S T≤articleRAMPriceBudget20 S U := by
  unfold articleRAMPriceBudget20
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  omega

theorem article_initialized_RAM_bound_of_price20 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (diameter : DiameterAtMostThree (simpleOf G))
    (C : Nat) (price : articlePrice20 G s≤C*(inputSize18 ⟨n,G,s⟩+100)^170*(articleEvents18 G s+1)^4) :
    ∃ticks,ArticleRAMExecution20 G s ticks ∧
      ticks≤articleRAMCoefficient20 C*(inputSize18 ⟨n,G,s⟩+100)^5100*(articleEvents18 G s+1)^120 := by
  obtain ⟨ticks,run,paid⟩ := article_ram_execution_price20 G s hs he diameter
  exact ⟨ticks,run,paid.trans ((article_ram_price_mono20 _ _ _ price).trans (article_ram_price_polynomial20 _ _ _))⟩

end SmallDiameterColoring.D3C65.OrdinaryControl20
