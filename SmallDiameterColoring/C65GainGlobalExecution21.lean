import SmallDiameterColoring.C65GainGlobalCatalog21
import SmallDiameterColoring.C65GainNodeCosts21
import SmallDiameterColoring.C65GainInputRAM21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 CommonMemory14 SIM16.BinaryInput
open Physical19 Physical20 Physical21 Solver18 SamplingRAM20 Input21
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

attribute [local irreducible] gainControlProgram21

def gainControlNodeTariff21 (p : Problem18) : Nat :=
  (gainControlProgram21.length+1)*nodeTariff21 p

/-- The only node provider used below is the constructed closed generalized
dispatcher. Its argument is the physical input, not the source answer. -/
theorem gain_control_node_source_execution21 (p : Problem18) (s : Flat19 p.vertices)
    (source : decode19 s=p.data) (cap : CanonicalFlat21 s) :
    ∃out,BoundedRun gainControlProgram21 [.nat p.vertices,stateVal s.domains,pairsVal s.tables]
      gainNodeBody21 (optionEnc20 listVal out) (gainControlNodeTariff21 p) ∧ GainExpansionRep21 p out := by
  let actual : Problem18:=⟨p.vertices,decode19 s⟩
  have same:actual=p := by
    change (⟨p.vertices,decode19 s⟩:Problem18)=p
    calc
      _=(⟨p.vertices,p.data⟩:Problem18) :=
        congrArg (fun I : Instance p.vertices => (⟨p.vertices,I⟩:Problem18)) source
      _=p := by rfl
  obtain ⟨out,⟨t,ev,paid⟩,rep⟩:=gain_control_node_execution21 s cap
  have paidActual:t≤gainControlNodeTariff21 actual :=
    paid.trans (Nat.mul_le_mul_left (gainControlProgram21.length+1)
      (gain_node_fee_source_bound21 s cap))
  have repActual:GainExpansionRep21 actual out := by
    dsimp only [actual]
    cases choice:nativeExpansion21 (⟨p.vertices,decode19 s⟩:Problem18) <;> cases out <;>
      simpa only [GainExpansionRep21,ExpansionRep21,choice] using rep
  have encode:preliminaryOptionVal21 out=optionEnc20 listVal out := by cases out <;> rfl
  rw [encode] at ev
  have paidFinal:t≤gainControlNodeTariff21 p := by simpa only [same] using paidActual
  have repFinal:GainExpansionRep21 p out:=same ▸ repActual
  exact ⟨out,⟨t,ev,paidFinal⟩,repFinal⟩

/-- Actual whole-program Eval, with no operational execution provider left
as a hypothesis. Its measure comes from paid initial propagation. -/
theorem gain_control_article_closed_execution21 {n : Nat} (s : Flat19 n) (cap : CanonicalFlat21 s) :
    BoundedRun gainControlProgram21 [.nat n,stateVal s.domains,pairsVal s.tables] gainArticleBody21
      (answerVal21 (articleSolve18 (decode19 s)))
      (gainArticlePrice21 gainControlProgram21 gainControlNodeTariff21 s) := by
  exact gain_article_execution21 gainControlProgram21 gainNodeBody21 gain_control_recursion_code21
    gain_control_closure_preservation21
    (gain_control_closure_preservation21 9008 completeCloseBody19 rfl)
    gain_control_mu_scan_lookup21 gain_control_mu_lookup21 gainControlNodeTariff21
    gain_control_node_source_execution21 s cap

def gainArticleRAMBudget21 {n : Nat} (s : Flat19 n) : Nat :=
  let N:=100*(n+10)^3
  N*(1024*(N+4)^5+N+11)+HeapControl14.machineCoefficient14*
    (N*(2*N+5)+1+gainArticlePrice21 gainControlProgram21 gainControlNodeTariff21 s+
      Code.codeWidth gainControlProgram21 gainArticleBody21+20)^30

/-- Paid input allocation followed by the conventional tariffed-RAM run. The
DataRuns trace erases the cost observer; the answer is physically represented. -/
def GainArticleRAMExecution21 {n : Nat} (s : Flat19 n) (ticks : Nat) : Prop :=
  let initial:=initialize15 [] (physicalProblemVal21 s)
  InputBuild15 [] (physicalProblemVal21 s) initial.memory initial.root initial.cost ∧
    ∃memory out charge,
      ticks=initial.cost+charge ∧
      HeapControl14.Runs gainControlProgram21 (Code.codeWidth gainControlProgram21 gainArticleBody21) charge
        ⟨initial.memory,.eval initial.root gainArticleBody21,[]⟩ ⟨memory,.ret out,[]⟩ ∧
      HeapControl14.DataRuns gainControlProgram21
        ⟨initial.memory,.eval initial.root gainArticleBody21,[]⟩ ⟨memory,.ret out,[]⟩ ∧
      Represents memory out (answerVal21 (articleSolve18 (decode19 s)))

theorem gain_article_initialized_RAM_execution21 {n : Nat} (s : Flat19 n) (cap : CanonicalFlat21 s) :
    ∃ticks,GainArticleRAMExecution21 s ticks ∧ ticks≤gainArticleRAMBudget21 s := by
  obtain ⟨t,ev,paid⟩:=gain_control_article_closed_execution21 s cap
  obtain ⟨build,memory,out,charge,run,data,rep,bound⟩:=paid_input_execution21 s cap ev
  let N:=100*(n+10)^3
  let initial:=initialize15 [] (physicalProblemVal21 s)
  refine ⟨initial.cost+charge,⟨build,memory,out,charge,rfl,run,data,rep⟩,?_⟩
  apply bound.trans
  unfold gainArticleRAMBudget21
  have mono:N*(2*N+5)+1+t+Code.codeWidth gainControlProgram21 gainArticleBody21+20≤
      N*(2*N+5)+1+gainArticlePrice21 gainControlProgram21 gainControlNodeTariff21 s+
        Code.codeWidth gainControlProgram21 gainArticleBody21+20 := by omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left HeapControl14.machineCoefficient14
    (Nat.pow_le_pow_left mono 30)) _

end
end SmallDiameterColoring.D3C65.Gain.Control21
