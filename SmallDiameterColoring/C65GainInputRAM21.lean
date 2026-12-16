import SmallDiameterColoring.C65GainBranchRepresentation21
import SmallDiameterColoring.C65InputBounds20
import SmallDiameterColoring.HeapMachineTheorem14

namespace SmallDiameterColoring.D3C65.Gain.Input21
open Exec SIM14 SIM14.Propagation CommonMemory14 SIM16.BinaryInput
open Physical19 Control21
set_option maxHeartbeats 1500000

/-- Physical occurrences are counted, including repeated forbidden entries. -/
def flatSize21 {n : Nat} (s : Flat19 n) : Nat := n+s.domains.length+s.tables.length+1

theorem tables_weight21 {n : Nat} (s : Flat19 n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    inputWeight15 (pairsVal s.tables)≤1+s.tables.length*(6*n+10) := by
  have words : ∀v∈s.tables.map pairVal,inputWeight15 v≤6*n+9 := by
    intro v hv
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hv
    have b:=bound z hz
    have a:=pointer_size_le_self z.1
    have c:=pointer_size_le_self z.2
    dsimp only [pairVal,inputWeight15]
    omega
  simpa only [pairsVal,List.length_map] using inputWeight_list15 _ _ words

theorem input_weight_size21 {n : Nat} (s : Flat19 n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    inputWeight15 (physicalProblemVal21 s)≤20*(flatSize21 s+10)^2 := by
  have table:=tables_weight21 s bound
  have state:=InputBounds20.state_weight20 s.domains
  have header:=pointer_size_le_self n
  let S:=flatSize21 s
  have hn : n≤S := by dsimp [S,flatSize21];omega
  have hl : s.domains.length≤S := by dsimp [S,flatSize21];omega
  have ht : s.tables.length≤S := by dsimp [S,flatSize21];omega
  calc
    inputWeight15 (physicalProblemVal21 s)≤
        (1+s.domains.length*(n+6))+(1+s.tables.length*(6*n+10))+n+5 := by
      dsimp only [physicalProblemVal21,listVal,List.foldr,inputWeight15]
      omega
    _≤(1+S*(S+6))+(1+S*(6*S+10))+S+5 := by gcongr
    _≤20*(flatSize21 s+10)^2 := by change _≤20*(S+10)^2;nlinarith

theorem input_weight_canonical21 {n : Nat} (s : Flat19 n) (h : CanonicalFlat21 s) :
    inputWeight15 (physicalProblemVal21 s)≤100*(n+10)^3 := by
  have table:=tables_weight21 s h.2.2
  have state:=InputBounds20.state_weight20 s.domains
  have header:=pointer_size_le_self n
  have raw : inputWeight15 (physicalProblemVal21 s)≤
      (1+s.domains.length*(n+6))+(1+s.tables.length*(6*n+10))+n+5 := by
    dsimp only [physicalProblemVal21,listVal,List.foldr,inputWeight15]
    omega
  calc
    _≤(1+3*n*(n+6))+(1+9*n*n*(6*n+10))+n+5 := by
      exact raw.trans (by gcongr <;> first | exact h.1 | exact h.2.1)
    _≤100*(n+10)^3 := by ring_nf;omega

theorem input_bits_size21 {n : Nat} (s : Flat19 n)
    (bound : ∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    (valueBits (physicalProblemVal21 s)).length≤60*(flatSize21 s+10)^2 := by
  have b:=(valueBits_length _).trans (Nat.mul_le_mul_left 3 (input_weight_size21 s bound))
  omega

theorem input_bits_canonical21 {n : Nat} (s : Flat19 n) (h : CanonicalFlat21 s) :
    (valueBits (physicalProblemVal21 s)).length≤300*(n+10)^3 := by
  have b:=(valueBits_length _).trans (Nat.mul_le_mul_left 3 (input_weight_canonical21 s h))
  omega

/-- This is the existing paid allocator trace for the exact three-field
environment; no parser or free initial memory is postulated. -/
theorem input_loader21 {n : Nat} (s : Flat19 n) (h : CanonicalFlat21 s) :
    let N:=100*(n+10)^3
    let initial:=initialize15 [] (physicalProblemVal21 s)
    InputBuild15 [] (physicalProblemVal21 s) initial.memory initial.root initial.cost ∧
      EnvRoot initial.memory [.nat n,stateVal s.domains,pairsVal s.tables] initial.root ∧
      initial.cost≤N*(1024*(N+4)^5+N+11) ∧ bits initial.memory≤N*(2*N+5)+1 :=
  bounded_input_initialization15 _ _ (input_weight_canonical21 s h)

/-- A compositional interface, discharged by the concrete global Eval proof:
the loader is paid and the cost-observer-free DataRuns trace is retained. -/
theorem paid_input_execution21 {n : Nat} (s : Flat19 n) (canonical : CanonicalFlat21 s)
    {p : Program} {entry : Expr} {v : Value} {t : Nat}
    (ev : Eval p [.nat n,stateVal s.domains,pairsVal s.tables] entry v t) :
    let N:=100*(n+10)^3
    let initial:=initialize15 [] (physicalProblemVal21 s)
    InputBuild15 [] (physicalProblemVal21 s) initial.memory initial.root initial.cost ∧
      ∃ h' out charge,
        HeapControl14.Runs p (Code.codeWidth p entry) charge
          ⟨initial.memory,.eval initial.root entry,[]⟩ ⟨h',.ret out,[]⟩ ∧
        HeapControl14.DataRuns p ⟨initial.memory,.eval initial.root entry,[]⟩ ⟨h',.ret out,[]⟩ ∧
        Represents h' out v ∧
        initial.cost+charge≤N*(1024*(N+4)^5+N+11)+
          HeapControl14.machineCoefficient14*(N*(2*N+5)+1+t+Code.codeWidth p entry+20)^30 := by
  obtain ⟨build,root,loader,memory⟩:=input_loader21 s canonical
  obtain ⟨h',out,charge,run,data,_,rep,_,_,_,_,cost⟩:=
    HeapControl14.eval_pointer_execution ev _ _ root
  refine ⟨build,h',out,charge,run,data,rep,?_⟩
  have machine:=cost.trans (Nat.mul_le_mul_left HeapControl14.machineCoefficient14
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right memory t) (Code.codeWidth p entry)) 20) 30))
  exact Nat.add_le_add loader machine

end SmallDiameterColoring.D3C65.Gain.Input21
