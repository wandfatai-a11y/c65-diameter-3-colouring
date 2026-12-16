import SmallDiameterColoring.C65IdentityCosts22

namespace SmallDiameterColoring.D3C65.Identity22
open Exec D3 SIM14 SIM14.Propagation SIM14.Input15 CommonMemory14
open Gain.Physical19
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
attribute [local irreducible] program22

def ramBudget22 {n : Nat} (G : EGraph n) (s : State n) : Nat :=
  let N:=100*(n+10)^3
  N*(1024*(N+4)^5+N+11)+HeapControl14.machineCoefficient14*
    (N*(2*N+5)+1+languagePrice22 G s+Code.codeWidth program22 entry22+20)^30

def RAMExecution22 {n : Nat} (G : EGraph n) (s : State n) (ticks : Nat) : Prop :=
  let initial:=initialize15 [] (graphInputValue15 G s)
  InputBuild15 [] (graphInputValue15 G s) initial.memory initial.root initial.cost ∧
    ∃memory out charge,ticks=initial.cost+charge ∧
      HeapControl14.Runs program22 (Code.codeWidth program22 entry22) charge
        ⟨initial.memory,.eval initial.root entry22,[]⟩ ⟨memory,.ret out,[]⟩ ∧
      HeapControl14.DataRuns program22
        ⟨initial.memory,.eval initial.root entry22,[]⟩ ⟨memory,.ret out,[]⟩ ∧
      Represents memory out (Gain.Control21.answerVal21 (solve22 G s))

theorem ram_execution22 {n : Nat} (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) :
    ∃ticks,RAMExecution22 G s ticks ∧ ticks≤ramBudget22 G s := by
  let input:=graphInputValue15 G s
  let initial:=initialize15 [] input
  let N:=100*(n+10)^3
  have weight:inputWeight15 input≤N := by
    have base:=InputBounds20.graph_input_weight_canonical20 (⟨n,G,s⟩:Solver18.Problem18) ⟨hs,he⟩
    apply base.trans
    dsimp only [N]
    gcongr <;> norm_num
  obtain ⟨build,env,loader,memory⟩:=bounded_input_initialization15 input N weight
  change initial.cost≤N*(1024*(N+4)^5+N+11) at loader
  change bits initial.memory≤N*(2*N+5)+1 at memory
  obtain ⟨t,ev,paid⟩:=identity_program_execution22 G s hs he
  obtain ⟨h',out,charge,run,data,halt,rep,live,hlen,addr,word,cost⟩:=
    HeapControl14.eval_pointer_execution ev initial.memory initial.root env
  refine ⟨initial.cost+charge,⟨build,h',out,charge,rfl,run,data,rep⟩,?_⟩
  have argument:bits initial.memory+t+Code.codeWidth program22 entry22+20≤
      N*(2*N+5)+1+languagePrice22 G s+Code.codeWidth program22 entry22+20 := by omega
  have machine:=cost.trans (Nat.mul_le_mul_left HeapControl14.machineCoefficient14
    (Nat.pow_le_pow_left argument 30))
  exact Nat.add_le_add loader machine

def ramCoefficient22 (A : Nat) : Nat :=
  10^25+HeapControl14.machineCoefficient14*
    (20501+A+Code.codeWidth program22 entry22+20)^30

private theorem loader_polynomial22 (n : Nat) :
    let N:=100*(n+10)^3
    N*(1024*(N+4)^5+N+11)≤10^25*(n+100)^18 := by
  dsimp only
  ring_nf
  omega

private theorem memory_polynomial22 (n : Nat) :
    let N:=100*(n+10)^3
    N*(2*N+5)+1≤20501*(n+100)^6 := by
  dsimp only
  ring_nf
  omega

/-- A single fixed polynomial RAM overhead is applied to the entire closed
article execution, including initialization. Its degree is independent of n. -/
theorem ram_budget_polynomial22 {n : Nat} (G : EGraph n) (s : State n) (A : Nat)
    (price : languagePrice22 G s≤
      A*(n+100)^170*(Gain.Solver18.articleEvents18 (decode19 (transformed22 G s))+1)^4) :
    ramBudget22 G s≤ramCoefficient22 A*(n+100)^5100*
      (Gain.Solver18.articleEvents18 (decode19 (transformed22 G s))+1)^120 := by
  let V:=n+100
  let E:=Gain.Solver18.articleEvents18 (decode19 (transformed22 G s))+1
  let Q:=V^170*E^4
  let N:=100*(n+10)^3
  let C:=20501+A+Code.codeWidth program22 entry22+20
  have vp:1≤V:=by dsimp only [V];omega
  have ep:1≤E:=by dsimp only [E];omega
  have v170:1≤V^170:=Nat.one_le_pow _ _ vp
  have e4:1≤E^4:=Nat.one_le_pow _ _ ep
  have e120:1≤E^120:=Nat.one_le_pow _ _ ep
  have small:V^6≤V^170:=Nat.pow_le_pow_right vp (by decide)
  have large:V^18≤V^5100:=Nat.pow_le_pow_right vp (by decide)
  have memory0: N*(2*N+5)+1≤20501*V^170 :=
    (memory_polynomial22 n).trans (Nat.mul_le_mul_left 20501 small)
  have memory:N*(2*N+5)+1≤20501*Q := by
    have paid:=memory0.trans (Nat.le_mul_of_pos_right _ (by omega : 0<E^4))
    simpa only [Q,Nat.mul_assoc] using paid
  have qp:1≤Q:=Nat.mul_pos (by omega) (by omega)
  have code:Code.codeWidth program22 entry22+20≤
      (Code.codeWidth program22 entry22+20)*Q :=
    Nat.le_mul_of_pos_right _ (by omega : 0<Q)
  have algorithm:languagePrice22 G s≤A*Q := by
    simpa only [Q,V,E,Nat.mul_assoc] using price
  have bound:N*(2*N+5)+1+languagePrice22 G s+
      Code.codeWidth program22 entry22+20≤C*Q := by
    have paid:=Nat.add_le_add (Nat.add_le_add memory algorithm) code
    simpa only [C,Nat.add_mul,Nat.add_assoc] using paid
  have power:=Nat.pow_le_pow_left bound 30
  have expand:(C*Q)^30=C^30*V^5100*E^120 := by
    simp only [Q,Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc]
  rw [expand] at power
  have machine:=Nat.mul_le_mul_left HeapControl14.machineCoefficient14 power
  have loader:N*(1024*(N+4)^5+N+11)≤10^25*V^5100*E^120 := by
    have first:=(loader_polynomial22 n).trans (Nat.mul_le_mul_left (10^25) large)
    exact first.trans (Nat.le_mul_of_pos_right _ (by omega : 0<E^120))
  have total:=Nat.add_le_add loader machine
  change _≤ramCoefficient22 A*V^5100*E^120
  change N*(1024*(N+4)^5+N+11)+HeapControl14.machineCoefficient14*
    (N*(2*N+5)+1+languagePrice22 G s+
      Code.codeWidth program22 entry22+20)^30≤_
  simpa only [ramCoefficient22,C,Nat.add_mul,Nat.mul_assoc] using total

theorem ram_bound22 :
    ∃A : Nat,∀{n : Nat} (G : EGraph n) (s : State n),s.length≤3*n → G.edges.length≤n*n →
      DiameterAtMostThree (simpleOf G) → ∃ticks,RAMExecution22 G s ticks ∧
        ticks≤A*(n+100)^5100*(Gain.Solver18.articleEvents18 (decode19 (transformed22 G s))+1)^120 := by
  obtain ⟨A,price⟩:=language_price_full_events22
  refine ⟨ramCoefficient22 A,?_⟩
  intro n G s hs he hd
  obtain ⟨ticks,run,paid⟩:=ram_execution22 G s hs he
  exact ⟨ticks,run,paid.trans (ram_budget_polynomial22 G s A (price G s hs he hd))⟩

end
end SmallDiameterColoring.D3C65.Identity22
