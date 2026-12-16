import SmallDiameterColoring.BinaryEqualityMachine10
import SmallDiameterColoring.Encoding

namespace SmallDiameterColoring
namespace InputEncoding10

open BinaryEquality10 (frame unframe encodePair)

def words : List (List Bool) → List Bool
  | [] => [false]
  | word::tail => true::(frame word++words tail)

theorem words_injective : Function.Injective words := by
  intro left
  induction left with
  | nil => intro right he; cases right <;> simp [words] at he ⊢
  | cons word tail ih =>
    intro right he
    cases right with
    | nil => simp [words] at he
    | cons other rest =>
      have h := congrArg List.tail he
      change frame word++words tail=frame other++words rest at h
      have hh := congrArg unframe h
      simp only [BinaryEquality10.unframe_frame] at hh
      have heq := Option.some.inj hh
      have hw := congrArg Prod.fst heq
      have ht := ih (congrArg Prod.snd heq)
      exact congrArg₂ List.cons hw ht

theorem words_length (input : List (List Bool)) (B : Nat)
    (h : ∀ word ∈ input, word.length≤B) : (words input).length ≤ input.length*(2*B+2)+1 := by
  induction input with
  | nil => simp [words]
  | cons word tail ih =>
    have hw := h word (by simp)
    have ht := ih (by intro w hw; exact h w (by simp [hw]))
    simp only [words,List.length_cons,List.length_append,BinaryEquality10.frame_length]
    nlinarith

def edgeWord {n : Nat} (edge : Fin n × Fin n) : List Bool :=
  frame edge.1.val.bits++edge.2.val.bits

theorem edgeWord_injective (n : Nat) : Function.Injective (@edgeWord n) := by
  intro p q he
  have hh := congrArg unframe he
  simp only [edgeWord,BinaryEquality10.unframe_frame] at hh
  have h := Option.some.inj hh
  exact Prod.ext (Fin.ext (BinaryEquality10.bits_injective (congrArg Prod.fst h)))
    (Fin.ext (BinaryEquality10.bits_injective (congrArg Prod.snd h)))

def input {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : List Bool :=
  frame n.bits++frame (words (g.edges.map edgeWord))++frame (words (s.map encodePair))

theorem input_header {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    unframe (input g s)=some (n.bits,frame (words (g.edges.map edgeWord))++frame (words (s.map encodePair))) := by
  simp only [input,List.append_assoc,BinaryEquality10.unframe_frame]

theorem input_injective {n : Nat} (g h : Exec.EGraph n) (s t : Exec.State n)
    (he : input g s=input h t) : g.edges=h.edges ∧ s=t := by
  have hh := congrArg unframe he
  simp only [input,List.append_assoc,BinaryEquality10.unframe_frame] at hh
  have htail := congrArg Prod.snd (Option.some.inj hh)
  have hm := congrArg unframe htail
  simp only [BinaryEquality10.unframe_frame] at hm
  have hp := Option.some.inj hm
  have hedge := words_injective (congrArg Prod.fst hp)
  have hlast := congrArg unframe (congrArg Prod.snd hp)
  have hA := BinaryEquality10.unframe_frame (words (s.map encodePair)) []
  have hB := BinaryEquality10.unframe_frame (words (t.map encodePair)) []
  simp only [List.append_nil] at hA hB
  rw [hA,hB] at hlast
  have hstate := words_injective (congrArg Prod.fst (Option.some.inj hlast))
  exact ⟨(List.map_injective_iff.mpr (edgeWord_injective n)) hedge,
    (List.map_injective_iff.mpr (BinaryEquality10.encodePair_injective n)) hstate⟩

theorem input_length_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    (input g s).length≤100*(n+2)^3 := by
  have hsize : n.size≤n := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
  have hw : ∀ e ∈ g.edges, (edgeWord e).length≤3*n.size+1 := by
    intro e he
    have h1 := Nat.size_le_size (Nat.le_of_lt e.1.isLt)
    have h2 := Nat.size_le_size (Nat.le_of_lt e.2.isLt)
    simp only [edgeWord,List.length_append,BinaryEquality10.frame_length,Nat.size_eq_bits_len]
    omega
  have hedge := words_length (g.edges.map edgeWord) (3*n.size+1) (by
    intro word hm
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    exact hw e he)
  have hstate := words_length (s.map encodePair) (2*n.size+3) (by
    intro word hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact BinaryEquality10.encodePair_length_bound p)
  simp only [List.length_map] at hedge hstate
  have hE : g.edges.length*(2*(3*n.size+1)+2)≤n*n*(2*(3*n+1)+2) := Nat.mul_le_mul he (by gcongr)
  have hS : s.length*(2*(2*n.size+3)+2)≤3*n*(2*(2*n+3)+2) := Nat.mul_le_mul hs (by gcongr)
  simp only [input,List.length_append,BinaryEquality10.frame_length,Nat.size_eq_bits_len]
  nlinarith

end InputEncoding10
end SmallDiameterColoring
