import SmallDiameterColoring.C65OrdinaryControlSource20
import SmallDiameterColoring.C65GainControlSource21
import Round23MemoryHistorical_BinaryTreeTM216

namespace SmallDiameterColoring.SIM23
open SIM14 (Value listVal)
open SIM14.HeapControl14 CommonMemory14
open SIM16.BinaryInput SIM16.BinaryTreeStack
open D3C65.Reconstruction20

-- Left-to-right, two bits per color and one bit for SAT/UNSAT. Nil is a
-- distinguished address, so success with zero vertices differs from UNSAT.
def writeColor (c : Nat) (tail : List Bool) : List Bool :=
  (c == 1)::(c == 2)::tail

def colorStream : List Nat → List Bool
  | [] => []
  | c::cs => writeColor c (colorStream cs)

def readColors (h : Heap) : Nat → Nat → Option (List Bool)
  | 0, addr => if addr = 0 then some [] else none
  | k+1, addr => do
    let .pair left right ← readData h addr | none
    let .atom c ← readData h left | none
    if c ≤ 2 then (readColors h k right).map (writeColor c) else none

def readAnswer (h : Heap) (n root : Nat) : Option (List Bool) :=
  if root = 0 then some [false] else do
    let .pair colors 0 ← readData h root | none
    (readColors h n colors).map (true :: ·)

theorem readColors_exact {h : Heap} {addr : Nat} (cs : List Nat)
    (rep : Represents h addr (colorWords20 cs)) (valid : ∀ c ∈ cs, c ≤ 2) :
    readColors h cs.length addr = some (colorStream cs) := by
  induction cs generalizing addr with
  | nil =>
    change Represents h addr .nil at rep
    cases rep
    rfl
  | cons c tail ih =>
    change Represents h addr (.pair (.nat c) (colorWords20 tail)) at rep
    cases rep with
    | pair ptrRead atom tailRep =>
      have cValid := valid c (by simp)
      have tailValid : ∀ x ∈ tail, x ≤ 2 := fun x hx => valid x (by simp [hx])
      cases atom with
      | atom cRead =>
        simp [readColors, readData_exact, ptrRead, cRead, cValid, ih tailRep tailValid, colorStream]

theorem colorStream_length (cs : List Nat) : (colorStream cs).length = 2*cs.length := by
  induction cs with
  | nil => rfl
  | cons c tail ih => simp only [colorStream,writeColor,List.length_cons,ih]; omega

theorem readAnswer_some {h : Heap} {root : Nat} {cs : List Nat}
    (rep : Represents h root (.pair (colorWords20 cs) .nil)) (valid : ∀ c ∈ cs, c ≤ 2) :
    readAnswer h cs.length root = some (true::colorStream cs) := by
  cases rep with
  | pair ptrRead colors empty =>
    cases empty
    have notNull : root ≠ 0 := by intro eq; subst root; contradiction
    simp [readAnswer, notNull, readData_exact, ptrRead, readColors_exact cs colors valid]

theorem readAnswer_none (h : Heap) (n : Nat) : readAnswer h n 0 = some [false] := rfl

open D3C65.OrdinaryControl20

theorem ordinary_output_serialized {n : Nat} (answer : Option (Coloring n))
    {h : Heap} {root : Nat} (rep : Represents h root (answerVal20 answer)) :
    ∃ word, readAnswer h n root = some word ∧ word.length ≤ 2*n+1 ∧
      word = (match answer with
        | none => [false]
        | some f => true::colorStream (coloringWords20 f)) := by
  cases answer with
  | none =>
    change Represents h root .nil at rep
    cases rep
    exact ⟨[false], rfl, by simp, rfl⟩
  | some f =>
    have size : (coloringWords20 f).length = n := by simp [coloringWords20]
    have legal : ∀ c ∈ coloringWords20 f, c ≤ 2 := by
      intro c member
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp member
      have := (f v).isLt
      omega
    have serialized := readAnswer_some rep legal
    rw [size] at serialized
    exact ⟨_,serialized,by simp [colorStream_length,size],rfl⟩

theorem gain_output_serialized {n : Nat} (answer : Option (Coloring n))
    {h : Heap} {root : Nat} (rep : Represents h root (D3C65.Gain.Control21.answerVal21 answer)) :
    ∃ word, readAnswer h n root = some word ∧ word.length ≤ 2*n+1 ∧
      word = (match answer with
        | none => [false]
        | some f => true::colorStream (coloringWords20 f)) :=
  ordinary_output_serialized answer (by cases answer <;> exact rep)

-- Actual finite-machine parser/splitter for one whole framed input Value.
-- This endpoint is still a wire on a stack, before allocating its semantic heap.
theorem read_binary_wire (input : Value) :
    ∃ final, Nonempty (Turing.EvalsToInTime machineStep
      (embed ⟨.scan,valueBits input,[false],[],[]⟩ none) (some final)
      (2*(valueBits input).length+3)) ∧
      machineStep final = none ∧ final.stk 0 = [] ∧ final.stk 3 = valueBits input := by
  obtain ⟨final,run,halt,left,_,_,wire⟩ := value_machine_execution16 input []
  exact ⟨final,by simpa using run,halt,left,wire⟩

-- Test zero vertices, a real color, and a malformed result as separate cases.
#guard readAnswer [] 0 0 == some [false]
#guard readAnswer [.pair 0 0] 0 1 == some [true]
#guard readAnswer [.atom 2, .pair 1 0, .pair 2 0] 1 3 == some [true,false,true]
#guard readAnswer [.atom 3, .pair 1 0, .pair 2 0] 1 3 == none

#print axioms read_binary_wire
#print axioms ordinary_output_serialized
#print axioms gain_output_serialized
end SmallDiameterColoring.SIM23
