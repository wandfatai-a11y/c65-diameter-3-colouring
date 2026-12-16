import SmallDiameterColoring.C65GainNode21
import SmallDiameterColoring.C65GainMacroCosts21
import SmallDiameterColoring.C65GainMacroVisitSource21
import SmallDiameterColoring.C65GainPreliminaryDispatcherCosts21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 Physical19 Physical20 Physical21 SamplingRAM21 SamplingRAM20 Parameters18 Solver18
open SIM14 SIM14.Propagation SIM14.Catalog20 Ordinary20
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
noncomputable section

attribute [local irreducible] gainNodeProgram21 macroEntryProgram21 preliminaryDispatcherProgram21 b4Program21 computedRuleProgram21

def nodePreliminaryCoefficient21 : Nat :=
  10^160*(preliminaryDispatcherProgram21.length+b4Program21.length+computedRuleProgram21.length+10)^8

def nodeCoefficient21 : Nat :=
  10^6*(gainNodeProgram21.length+1)+10^13*(gainNodeProgram21.length+1)+
    (gainNodeProgram21.length+1)*nodePreliminaryCoefficient21+
    (gainNodeProgram21.length+1)*macroEntryCoefficient21 macroEntryProgram21+
    (5*gainNodeProgram21.length+400)

/-- A single absolute polynomial and a fixed fourth power of the already
certified Gain event charge. This is a mathematical tariff, not an opcode. -/
def nodeTariff21 (p : Problem18) : Nat :=
  nodeCoefficient21*(p.vertices+100)^170*(directEvents18 p+1)^4

private theorem node_macro_fee_bound21 {n : Nat} (s : Flat19 n) (cap : CanonicalFlat21 s) :
    (if h:largeCheck18 (mu s.domains)=true then
      match Phase18.selectRule18 (decode19 s) with
      | none => (gainNodeProgram21.length+1)*macroEntryFee21 macroEntryProgram21 s h
      | some _ => 0
     else 0)≤
      ((gainNodeProgram21.length+1)*macroEntryCoefficient21 macroEntryProgram21)*
        (n+100)^170*(directEvents18 ⟨n,decode19 s⟩+1)^4 := by
  by_cases large:largeCheck18 (mu s.domains)=true
  · rw [dif_pos large]
    cases selected:Phase18.selectRule18 (decode19 s) with
    | some r => simp only [selected];exact Nat.zero_le _
    | none =>
      simp only [selected]
      have source:=macro_entry_fee_polynomial21 macroEntryProgram21 s cap large
      have visits:=macro_visits_direct_events21 s large selected
      have power:=Nat.pow_le_pow_left visits 4
      have promoted:=source.trans (Nat.mul_le_mul_left
        (macroEntryCoefficient21 macroEntryProgram21*(n+100)^170) power)
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (gainNodeProgram21.length+1) promoted
  · rw [dif_neg large]
    exact Nat.zero_le _

/-- No operational provider is assumed: the fee belongs to the concrete node
whose closed Eval and source correspondence were compiled in C65GainNode21. -/
theorem gain_node_fee_source_bound21 {n : Nat} (s : Flat19 n) (cap : CanonicalFlat21 s) :
    gainNodeFee21 s≤nodeTariff21 ⟨n,decode19 s⟩ := by
  let P:=gainNodeProgram21
  let m:=mu s.domains
  let Z:=(n+100)^170
  let W:=(directEvents18 ⟨n,decode19 s⟩+1)^4
  have zp:1≤Z:=Nat.one_le_pow _ _ (by omega)
  have wp:1≤W:=Nat.one_le_pow _ _ (by omega)
  have mn:m≤n:=D2.mu_le_vertices s.domains
  have promote (k a : Nat) (hk:k≤170) (ha:a≤100) : (n+a)^k≤Z :=
    (Nat.pow_le_pow_left (by omega : n+a≤n+100) k).trans
      (Nat.pow_le_pow_right (by omega) hk)
  have mu0:=muTime_polynomial P n
  have measured:muTime P n≤(10^6*(P.length+1))*Z*W := by
    have bound:=mu0.trans (Nat.mul_le_mul_left _ (promote 5 5 (by decide) (by decide)))
    exact bound.trans (Nat.le_mul_of_pos_right _ (by omega))
  have parameterPower:(m+20)^18≤Z :=
    (Nat.pow_le_pow_left (by omega : m+20≤n+100) 18).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 18≤170))
  have parameter:largeTime20 P m≤(10^13*(P.length+1))*Z*W := by
    have bound:=(sampling_parameters_time_polynomial20 P m).2.2.trans
      (Nat.mul_le_mul_left _ parameterPower)
    exact bound.trans (Nat.le_mul_of_pos_right _ (by omega))
  have selected0:=preliminary_dispatcher_polynomial21 s cap
  have selected:preliminaryDispatcherFee21 s≤nodePreliminaryCoefficient21*Z*W := by
    have bound:preliminaryDispatcherFee21 s≤nodePreliminaryCoefficient21*Z := by
      exact selected0.trans (by
        change nodePreliminaryCoefficient21*(n+20)^56≤nodePreliminaryCoefficient21*Z
        exact Nat.mul_le_mul_left _ (promote 56 20 (by decide) (by decide)))
    exact bound.trans (Nat.le_mul_of_pos_right _ (by omega))
  have selectedPaid:=Nat.mul_le_mul_left (P.length+1) selected
  have macroPaid:=node_macro_fee_bound21 s cap
  have fixed:5*P.length+400≤(5*P.length+400)*Z*W :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  change _≤nodeCoefficient21*Z*W
  have total:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add measured parameter)
    selectedPaid) macroPaid) fixed
  calc
    gainNodeFee21 s=muTime P n+largeTime20 P m+(P.length+1)*preliminaryDispatcherFee21 s+
      (if h:largeCheck18 (mu s.domains)=true then
        match Phase18.selectRule18 (decode19 s) with
        | none => (P.length+1)*macroEntryFee21 macroEntryProgram21 s h
        | some _ => 0
       else 0)+(5*P.length+400) := by
        unfold gainNodeFee21
        dsimp only [P,m]
        by_cases hh:largeCheck18 (mu s.domains)=true
        · simp only [dif_pos hh]
          cases choice:Phase18.selectRule18 (decode19 s) <;> simp only [choice] <;> omega
        · simp only [dif_neg hh]
          omega
    _≤_ := total
    _=nodeCoefficient21*Z*W := by
      simp only [P,Z,W,nodeCoefficient21,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

end
end SmallDiameterColoring.D3C65.Gain.Control21
