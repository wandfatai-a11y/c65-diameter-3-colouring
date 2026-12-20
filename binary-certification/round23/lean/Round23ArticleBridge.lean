import Round23Trace
import Round23MixedControl
import SmallDiameterColoring.C65TimeBound20
import SmallDiameterColoring.C65GainTimeBound21
import SmallDiameterColoring.C65IdentityTimeBound22
import SmallDiameterColoring.C65FixedOverhead19

namespace SmallDiameterColoring.SIM23
open SIM14 (Program Expr Value)
open CommonMemory14 SIM14.HeapControl14
open D3C65.Analysis D3C65.Analysis19

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

-- One common boundary for the three published runs. InputBuild15 consumes a
-- semantic Value. The binary loader must still realize this on the chosen tape.
def ArticleBoundary (program : Program) (entry : Expr) (width : Nat)
    (input output : Value) (total : Nat) : Prop :=
  let init := initialize15 [] input
  InputBuild15 [] input init.memory init.root init.cost ∧
  ∃ heap addr charge,
    let start : Config := ⟨init.memory,.eval init.root entry,[]⟩
    let stop : Config := ⟨heap,.ret addr,[]⟩
    Runs program width charge start stop ∧
    runFuel program total start = stop ∧
    dataStep program stop = none ∧
    Represents heap addr output ∧
    total = init.cost + charge

theorem build_boundary {program : Program} {entry : Expr} {width total : Nat}
    {input output : Value} {heap : Heap} {addr charge : Nat}
    (build : InputBuild15 [] input (initialize15 [] input).memory
      (initialize15 [] input).root (initialize15 [] input).cost)
    (run : Runs program width charge
      ⟨(initialize15 [] input).memory,.eval (initialize15 [] input).root entry,[]⟩
      ⟨heap,.ret addr,[]⟩)
    (result : Represents heap addr output) (total_eq : total = (initialize15 [] input).cost+charge) :
    ArticleBoundary program entry width input output total :=
  ⟨build,heap,addr,charge,run,runFuel_of_priced_halt run rfl total (by omega),rfl,result,total_eq⟩

theorem input_build_heap_bits (h : Heap) (v : Value) :
    bits (initialize15 h v).memory ≤ bits h + (initialize15 h v).cost := by
  induction v generalizing h with
  | nil => simp [initialize15]
  | nat n =>
    have room := bits_allocate_growth h (.atom n)
    simp only [initialize15]
    omega
  | pair a b ia ib =>
    have ha := ia h
    have hb := ib (initialize15 h a).memory
    have hm := bits_allocate_growth
      (initialize15 (initialize15 h a).memory b).memory
      (.pair (initialize15 h a).root (initialize15 (initialize15 h a).memory b).root)
    simp only [initialize15]
    omega

theorem initialized_prefix_storage {p : Program} {entry : Expr} {cw charge : Nat}
    (input : Value) {cfg : Config}
    (run : Runs p cw charge
      ⟨(initialize15 [] input).memory,.eval (initialize15 [] input).root entry,[]⟩ cfg) :
    let paid := (initialize15 [] input).cost+charge+1
    SIM16.UnaryAddress.AddressBound cfg ∧
    (Round23.Memory.heapCode cfg.heap).length ≤ (8*paid+14)*paid+1 ∧
    ∃ bits, ConfigWord p entry cfg bits ∧
      bits.length ≤ 12*paid
        + 2*(charge+1)*(16*(SIM14.Code.codeWidth p entry+paid+4)+20)+11 := by
  let init := initialize15 [] input
  let paid := init.cost+charge+1
  have initBits := input_build_heap_bits [] input
  change bits init.memory ≤ 1+init.cost at initBits
  have heap := priced_run_heap_bits run
  change bits cfg.heap ≤ bits init.memory+charge at heap
  have heapCap : bits cfg.heap ≤ paid := by dsimp [paid]; omega
  have rep := (initialize_representation15 [] input).1
  have currAddr := rep.address_bound
  have heapLen := length_le_bits init.memory
  have rootCap : init.root.size+charge ≤ paid := by
    have hr := pointer_size_le_self init.root
    change init.root ≤ init.memory.length at currAddr
    dsimp [paid]
    omega
  have addresses := (SIM16.UnaryAddress.runs_address_bound run
    (SIM16.UnaryAddress.initialize_address_bound input entry)).2
  refine ⟨addresses,(Round23.Memory.address_safe_heapCode_length cfg addresses).trans ?_,?_⟩
  · change _ ≤ (8*paid+14)*paid+1
    gcongr
  · obtain ⟨word, encoded, bound⟩ := prefix_config_word run
    refine ⟨word,encoded,bound.trans ?_⟩
    change _ ≤ 12*paid+2*(charge+1)*(16*(SIM14.Code.codeWidth p entry+paid+4)+20)+11
    have startHeap : bits init.memory+charge ≤ paid := by dsimp [paid]; omega
    have codeBound : SIM14.Code.codeWidth p entry+init.root.size+charge ≤
        SIM14.Code.codeWidth p entry+paid := by omega
    gcongr

theorem boundary_final_heap_bits {p : Program} {e : Expr} {cw T : Nat} {input output : Value}
    (run : ArticleBoundary p e cw input output T) :
    ∃ h addr, Represents h addr output ∧ (heapWord h).length ≤ 6*(T+1) := by
  obtain ⟨_,h,addr,t,priced,_,_,rep,price⟩ := run
  have mid := input_build_heap_bits [] input
  have final := priced_run_heap_bits priced
  have bound := heapWord_length h
  change bits (initialize15 [] input).memory ≤ 1+(initialize15 [] input).cost at mid
  dsimp only at final
  exact ⟨h,addr,rep,by omega⟩

theorem initialized_prefix_mixed_word {p : Program} {entry : Expr} {cw charge : Nat}
    (input : Value) {cfg : Config}
    (run : Runs p cw charge
      ⟨(initialize15 [] input).memory,.eval (initialize15 [] input).root entry,[]⟩ cfg) :
    let paid := (initialize15 [] input).cost+charge+1
    ∃ word, MixedConfigWord p entry cfg word ∧
      word.length ≤ 2*((8*paid+14)*paid+1)
        + 2*(charge+1)*(16*(controlConstant p entry+paid)+20)+11 := by
  let init := initialize15 [] input
  let paid := init.cost+charge+1
  obtain ⟨addresses,_,compact,valid,_⟩ := initialized_prefix_storage input run
  obtain ⟨word, encoded, bound⟩ := mixedConfigWord_bound addresses valid
  have initBits := input_build_heap_bits [] input
  change bits init.memory ≤ 1+init.cost at initBits
  have heap := priced_run_heap_bits run
  change bits cfg.heap ≤ bits init.memory+charge at heap
  have heapCap : bits cfg.heap ≤ paid := by dsimp [paid]; omega
  have refCap := (Nat.le_add_right cfg.heap.length 1).trans ((length_le_bits cfg.heap).trans heapCap)
  have width : WidthBound init.root.size ⟨init.memory,.eval init.root entry,[]⟩ := by
    simp [WidthBound,Mode.width]
  have stack := (priced_control_growth run init.root.size width).2
  change cfg.stack.length ≤ 0+charge at stack
  refine ⟨word,encoded,bound.trans ?_⟩
  change _ ≤ 2*((8*paid+14)*paid+1)+2*(charge+1)*(16*(controlConstant p entry+paid)+20)+11
  gcongr <;> omega

section Applications
open Exec D3 D3C65 D3C65.Solver18 D3C65.Ordinary19 D3C65.OrdinaryControl20
open D3C65.Gain.Physical19

theorem ordinary_article_boundary {n : Nat} (G : EGraph n) (s : State n) {t : Nat}
    (run : ArticleRAMExecution20 G s t) :
    ArticleBoundary articleControlProgram20 articleControlBody20 articleRAMWidth20
      (graphInputValue15 G s) (answerVal20 (articleSolve18 G s)) t := by
  obtain ⟨heap, addr, charge, build, priced, _, _, answer, total⟩ := run
  exact build_boundary build priced answer total

theorem gain_article_boundary {n : Nat} (s : Flat19 n) {t : Nat}
    (run : Gain.Control21.GainArticleRAMExecution21 s t) :
    ArticleBoundary Gain.Control21.gainControlProgram21 Gain.Control21.gainArticleBody21
      (SIM14.Code.codeWidth Gain.Control21.gainControlProgram21 Gain.Control21.gainArticleBody21)
      (Gain.Control21.physicalProblemVal21 s)
      (Gain.Control21.answerVal21 (Gain.Solver18.articleSolve18 (decode19 s))) t := by
  obtain ⟨build, heap, addr, charge, total, priced, _, answer⟩ := run
  exact build_boundary build priced answer total

theorem identity_article_boundary {n : Nat} (G : EGraph n) (s : State n) {t : Nat}
    (run : Identity22.RAMExecution22 G s t) :
    ArticleBoundary Identity22.program22 Identity22.entry22
      (SIM14.Code.codeWidth Identity22.program22 Identity22.entry22)
      (graphInputValue15 G s) (Gain.Control21.answerVal21 (Identity22.solve22 G s)) t := by
  obtain ⟨build, heap, addr, charge, total, priced, _, answer⟩ := run
  exact build_boundary build priced answer total

-- One interface to the existing global bounds. These corollaries certify
-- deterministic observer-free pointer execution within the RAM estimates.
def BoundedBoundary (K : ℝ) (v degree measure : Nat)
    (program : Program) (entry : Expr) (width : Nat) (input output : Value) : Prop :=
  ∃ t, ArticleBoundary program entry width input output t ∧
    (t:ℝ) ≤ K*(v+100:ℝ)^degree*weight 128849018880 measure

theorem ordinary_certified_boundary :
    ∃ K : ℝ, 0 < K ∧ ∀ p : Problem18, Canonical19 p →
    DiameterAtMostThree (simpleOf p.graph) →
    BoundedBoundary K p.vertices 10320 (articleMeasure18 p.graph p.state)
      articleControlProgram20 articleControlBody20 articleRAMWidth20
      (graphInputValue15 p.graph p.state) (answerVal20 (articleSolve18 p.graph p.state)) := by
  obtain ⟨K,hK,bound⟩ := c65_time_bound
  refine ⟨K,hK,?_⟩
  intro p h d
  obtain ⟨t,run,price,_⟩ := bound p h d
  exact ⟨t,ordinary_article_boundary p.graph p.state run,price⟩

theorem gain_certified_boundary :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : Nat} (s : Flat19 n), Gain.Control21.CanonicalFlat21 s →
    DiameterAtMostThree (Gain.strongShadow (decode19 s)) →
    BoundedBoundary K n 5220 (Gain.Solver18.articleMeasure18 (decode19 s))
      Gain.Control21.gainControlProgram21 Gain.Control21.gainArticleBody21
      (SIM14.Code.codeWidth Gain.Control21.gainControlProgram21 Gain.Control21.gainArticleBody21)
      (Gain.Control21.physicalProblemVal21 s)
      (Gain.Control21.answerVal21 (Gain.Solver18.articleSolve18 (decode19 s))) := by
  obtain ⟨K,hK,bound⟩ := Gain.c65g_time_bound
  refine ⟨K,hK,?_⟩
  intro n s h d
  obtain ⟨t,run,price,_⟩ := bound s h d
  exact ⟨t,gain_article_boundary s run,price⟩

theorem identity_certified_boundary :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : Nat} (G : EGraph n) (s : State n),
    s.length ≤ 3*n → G.edges.length ≤ n*n → DiameterAtMostThree (simpleOf G) →
    BoundedBoundary K n 5220 (articleMeasure18 G s)
      Identity22.program22 Identity22.entry22
      (SIM14.Code.codeWidth Identity22.program22 Identity22.entry22)
      (graphInputValue15 G s) (Gain.Control21.answerVal21 (Identity22.solve22 G s)) := by
  obtain ⟨K,hK,bound⟩ := c65_identity_time_bound22
  refine ⟨K,hK,?_⟩
  intro n G s hs he d
  obtain ⟨t,run,price,_⟩ := bound G s hs he d
  exact ⟨t,identity_article_boundary G s run,price⟩

end Applications

noncomputable section

-- The input cost is included through a separate bound on the binary length,
-- which may have a larger polynomial degree than the source RAM estimate.
theorem compose_bit_cost {n m D Q k T L B : Nat} {coef loader A C : ℝ}
    (hCoef : 0 ≤ coef) (hLoader : 0 ≤ loader) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ram : (T:ℝ) ≤ coef*(n+100:ℝ)^D*weight C m)
    (length : (L:ℝ) ≤ loader*(n+100:ℝ)^Q)
    (simulation : (B:ℝ) ≤ A*((T:ℝ)+L+1)^k) :
    (B:ℝ) ≤ (A+1)*(coef+loader+2)^k*(n+100:ℝ)^(max D Q*k)*weight ((k:ℝ)*C) m := by
  have hN : (1:ℝ) ≤ n+100 := by linarith [show (0:ℝ) ≤ n by positivity]
  have hW : 1 ≤ weight C m := by
    unfold weight
    exact Real.one_le_rpow (by norm_num) (mul_nonneg hC (psi_nonneg _))
  let P : ℝ := (n+100:ℝ)^(max D Q)
  have hP : 1 ≤ P := one_le_pow₀ hN
  have hd : (n+100:ℝ)^D ≤ P := pow_le_pow_right₀ hN (Nat.le_max_left _ _)
  have hq : (n+100:ℝ)^Q ≤ P := pow_le_pow_right₀ hN (Nat.le_max_right _ _)
  have hr : (T:ℝ) ≤ coef*P*weight C m :=
    ram.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hCoef) (by linarith))
  have hl : (L:ℝ) ≤ loader*P*weight C m :=
    length.trans ((mul_le_mul_of_nonneg_left hq hLoader).trans
      (le_mul_of_one_le_right (mul_nonneg hLoader (by linarith)) hW))
  have hs : 1 ≤ P*weight C m := one_le_mul_of_one_le_of_one_le hP hW
  have base : (T:ℝ)+L+1 ≤ (coef+loader+2)*P*weight C m := by linarith only [hr, hl, hs]
  have enlarge : A*((T:ℝ)+L+1)^k ≤ (A+1)*(((coef+loader+2)*P*weight C m)^k) := by
    apply mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) base k) (by positivity)
    linarith
  refine simulation.trans (enlarge.trans_eq ?_)
  rw [mul_pow, mul_pow, weight_nat_power19, ←pow_mul]
  ring

#print axioms ordinary_article_boundary
#print axioms gain_article_boundary
#print axioms identity_article_boundary
#print axioms boundary_final_heap_bits
#print axioms initialized_prefix_storage
#print axioms initialized_prefix_mixed_word
#print axioms compose_bit_cost
#print axioms ordinary_certified_boundary
#print axioms gain_certified_boundary
#print axioms identity_certified_boundary
end
end SmallDiameterColoring.SIM23
