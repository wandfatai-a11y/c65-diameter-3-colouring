import SmallDiameterColoring.C65GainGlobalExecution21
import SmallDiameterColoring.C65GainArticleCosts21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec D3 SIM14 SIM14.Propagation Physical19 Solver18
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

attribute [local irreducible] gainControlProgram21

def gainRAMCoefficient21 (A : Nat) : Nat :=
  10^25+HeapControl14.machineCoefficient14*
    (20501+A+Code.codeWidth gainControlProgram21 gainArticleBody21+20)^30

private theorem gain_loader_polynomial21 (n : Nat) :
    let N:=100*(n+10)^3
    N*(1024*(N+4)^5+N+11)≤10^25*(n+100)^18 := by
  dsimp only
  ring_nf
  omega

private theorem gain_memory_polynomial21 (n : Nat) :
    let N:=100*(n+10)^3
    N*(2*N+5)+1≤20501*(n+100)^6 := by
  dsimp only
  ring_nf
  omega

/-- A single fixed polynomial RAM overhead is applied to the entire closed
article execution, including initialization. Its degree is independent of n. -/
theorem gain_article_RAM_budget_polynomial21 {n : Nat} (s : Flat19 n) (A : Nat)
    (price : gainArticlePrice21 gainControlProgram21 gainControlNodeTariff21 s≤
      A*(n+100)^170*(articleEvents18 (decode19 s)+1)^4) :
    gainArticleRAMBudget21 s≤gainRAMCoefficient21 A*(n+100)^5100*
      (articleEvents18 (decode19 s)+1)^120 := by
  let V:=n+100
  let E:=articleEvents18 (decode19 s)+1
  let Q:=V^170*E^4
  let N:=100*(n+10)^3
  let C:=20501+A+Code.codeWidth gainControlProgram21 gainArticleBody21+20
  have vp:1≤V:=by dsimp only [V];omega
  have ep:1≤E:=by dsimp only [E];omega
  have v170:1≤V^170:=Nat.one_le_pow _ _ vp
  have e4:1≤E^4:=Nat.one_le_pow _ _ ep
  have e120:1≤E^120:=Nat.one_le_pow _ _ ep
  have small:V^6≤V^170:=Nat.pow_le_pow_right vp (by decide)
  have large:V^18≤V^5100:=Nat.pow_le_pow_right vp (by decide)
  have memory0: N*(2*N+5)+1≤20501*V^170 :=
    (gain_memory_polynomial21 n).trans (Nat.mul_le_mul_left 20501 small)
  have memory:N*(2*N+5)+1≤20501*Q := by
    have paid:=memory0.trans (Nat.le_mul_of_pos_right _ (by omega : 0<E^4))
    simpa only [Q,Nat.mul_assoc] using paid
  have qp:1≤Q:=Nat.mul_pos (by omega) (by omega)
  have code:Code.codeWidth gainControlProgram21 gainArticleBody21+20≤
      (Code.codeWidth gainControlProgram21 gainArticleBody21+20)*Q :=
    Nat.le_mul_of_pos_right _ (by omega : 0<Q)
  have algorithm:gainArticlePrice21 gainControlProgram21 gainControlNodeTariff21 s≤A*Q := by
    simpa only [Q,V,E,Nat.mul_assoc] using price
  have bound:N*(2*N+5)+1+gainArticlePrice21 gainControlProgram21 gainControlNodeTariff21 s+
      Code.codeWidth gainControlProgram21 gainArticleBody21+20≤C*Q := by
    have paid:=Nat.add_le_add (Nat.add_le_add memory algorithm) code
    simpa only [C,Nat.add_mul,Nat.add_assoc] using paid
  have power:=Nat.pow_le_pow_left bound 30
  have expand:(C*Q)^30=C^30*V^5100*E^120 := by
    simp only [Q,Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc]
  rw [expand] at power
  have machine:=Nat.mul_le_mul_left HeapControl14.machineCoefficient14 power
  have loader:N*(1024*(N+4)^5+N+11)≤10^25*V^5100*E^120 := by
    have first:=(gain_loader_polynomial21 n).trans (Nat.mul_le_mul_left (10^25) large)
    exact first.trans (Nat.le_mul_of_pos_right _ (by omega : 0<E^120))
  have total:=Nat.add_le_add loader machine
  change _≤gainRAMCoefficient21 A*V^5100*E^120
  change N*(1024*(N+4)^5+N+11)+HeapControl14.machineCoefficient14*
    (N*(2*N+5)+1+gainArticlePrice21 gainControlProgram21 gainControlNodeTariff21 s+
      Code.codeWidth gainControlProgram21 gainArticleBody21+20)^30≤_
  simpa only [gainRAMCoefficient21,C,Nat.add_mul,Nat.mul_assoc] using total

theorem gain_article_initialized_RAM_bound21 :
    ∃K : Nat,∀{n : Nat} (s : Flat19 n),CanonicalFlat21 s →
      DiameterAtMostThree (strongShadow (decode19 s)) →
      ∃ticks,GainArticleRAMExecution21 s ticks ∧
        ticks≤K*(n+100)^5100*(articleEvents18 (decode19 s)+1)^120 := by
  obtain ⟨A,priceBound⟩:=gain_article_price_full_events21
  refine ⟨gainRAMCoefficient21 A,?_⟩
  intro n s cap hd
  obtain ⟨ticks,execution,paid⟩:=gain_article_initialized_RAM_execution21 s cap
  exact ⟨ticks,execution,paid.trans (gain_article_RAM_budget_polynomial21 s A (priceBound s cap hd))⟩

end
end SmallDiameterColoring.D3C65.Gain.Control21
