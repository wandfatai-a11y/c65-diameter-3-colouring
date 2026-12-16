import SmallDiameterColoring.C65Representation18
import SmallDiameterColoring.C65GainStorage18
import SmallDiameterColoring.BinaryInputCorrectness16

namespace SmallDiameterColoring.D3C65.Physical19
open SIM14 CommonMemory14
open SIM16.BinaryInput

/-- A unary vertex header followed by the preserved binary Value codec.
    The header fixes an explicit input representation; no graph is given free. -/
def ordinaryBits19 {n : Nat} (G : Exec.EGraph n) (s : Exec.State n) : List Bool :=
  List.replicate n true ++ false::valueBits (SIM14.Input15.wireValue15 G s)

def ordinarySize19 {n : Nat} (G : Exec.EGraph n) (s : Exec.State n) : Nat :=
  (ordinaryBits19 G s).length

theorem value_weight_le_bits19 (v : Value) : inputWeight15 v≤(valueBits v).length := by
  induction v with
  | nil => simp [inputWeight15,valueBits]
  | nat n =>
    simp only [inputWeight15,valueBits,List.length_cons,BinaryEquality10.frame_length,
      ←Nat.size_eq_bits_len]
    omega
  | pair a b ha hb =>
    simp only [inputWeight15,valueBits,List.length_cons,List.length_append]
    omega

theorem list_weight_length19 (xs : List Value) : xs.length≤ inputWeight15 (listVal xs) := by
  induction xs with
  | nil => simp [listVal,inputWeight15]
  | cons x xs ih =>
    change xs.length+1≤ inputWeight15 x+inputWeight15 (listVal xs)+1
    omega

theorem ordinary_size_exact19 {n : Nat} (G : Exec.EGraph n) (s : Exec.State n) :
    ordinarySize19 G s=n+1+(valueBits (SIM14.Input15.wireValue15 G s)).length := by
  simp [ordinarySize19,ordinaryBits19,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem ordinary_header19 {n : Nat} (G : Exec.EGraph n) (s : Exec.State n) :
    (ordinaryBits19 G s).drop (n+1)=valueBits (SIM14.Input15.wireValue15 G s) := by
  simpa only [ordinaryBits19,List.length_replicate,List.drop_succ_cons,List.drop_zero] using (List.drop_append (l₁:=List.replicate n true) (l₂:=false::valueBits (SIM14.Input15.wireValue15 G s)) 1)

theorem ordinary_weight_size19 {n : Nat} (G : Exec.EGraph n) (s : Exec.State n) :
    inputWeight15 (SIM14.Input15.wireValue15 G s)≤ordinarySize19 G s := by
  rw [ordinary_size_exact19]
  have := value_weight_le_bits19 (SIM14.Input15.wireValue15 G s)
  omega

theorem ordinary_symbolic_size19 {n : Nat} (G : Exec.EGraph n) (s : Exec.State n) :
    Solver18.inputSize18 ⟨n,G,s⟩≤ordinarySize19 G s := by
  have eg := list_weight_length19 (SIM14.Input15.flatPairWords15 (G.edges.map SIM14.Propagation.indexPair))
  have st := list_weight_length19 (SIM14.Input15.flatPairWords15 (s.map SIM14.Propagation.indexPair))
  have flatlen : ∀xs : List (Nat×Nat),(SIM14.Input15.flatPairWords15 xs).length=2*xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [SIM14.Input15.flatPairWords15,List.flatMap_cons] at *; omega
  rw [flatlen,List.length_map] at eg st
  have weight := value_weight_le_bits19 (SIM14.Input15.wireValue15 G s)
  have counts : G.edges.length+s.length≤ inputWeight15 (SIM14.Input15.wireValue15 G s) := by
    dsimp only [SIM14.Input15.wireValue15,listVal,List.foldr,inputWeight15]
    dsimp only [listVal] at eg st
    omega
  have coded := counts.trans weight
  rw [ordinary_size_exact19]
  change n+G.edges.length+s.length+1≤_
  omega

/-- Paid initialization in the existing RAM memory model, with a bound in the
    explicitly defined physical input length. This is not a new binary CPU. -/
theorem ordinary_loader19 {n : Nat} (G : Exec.EGraph n) (s : Exec.State n) :
    let v:=SIM14.Input15.wireValue15 G s
    let N:=ordinarySize19 G s
    let initial:=initialize15 [] v
    InputBuild15 [] v initial.memory initial.root initial.cost ∧
      Represents initial.memory initial.root v ∧
      initial.cost≤N*(1024*(N+4)^5+N+11) ∧ bits initial.memory≤N*(2*N+5)+1 :=
  bounded_input_initialization15 _ _ (ordinary_weight_size19 G s)

/-- Dense CSP bits preserve all domain and forbidden-pair memberships, including
    loops. The header and payload are charged separately from parsing. -/
def gainBits19 {n : Nat} (s : Gain.Storage18.Stored18 n) : List Bool :=
  List.replicate n true ++ false::Gain.Storage18.storageBits18 s

theorem gain_bits_length19 {n : Nat} (s : Gain.Storage18.Stored18 n) :
    (gainBits19 s).length=n+1+3*n+9*n*n := by
  simp [gainBits19,Gain.Storage18.storage_bits_length18]
  omega

theorem gain_vertices_le_size19 {n : Nat} (s : Gain.Storage18.Stored18 n) :
    n≤(gainBits19 s).length := by rw [gain_bits_length19]; omega

theorem gain_header19 {n : Nat} (s : Gain.Storage18.Stored18 n) :
    (gainBits19 s).drop (n+1)=Gain.Storage18.storageBits18 s := by
  simpa only [gainBits19,List.length_replicate,List.drop_succ_cons,List.drop_zero] using (List.drop_append (l₁:=List.replicate n true) (l₂:=false::Gain.Storage18.storageBits18 s) 1)

end SmallDiameterColoring.D3C65.Physical19
