import SmallDiameterColoring.HeapControlMachine14

namespace SmallDiameterColoring.SIM14.HeapControl14

open CommonMemory14

theorem readList_positive (h : Heap) (ptr index : Nat) : 0<(readList h ptr index).2 := by
  cases index with
  | zero => simp only [readList]; omega
  | succ index => simp only [readList]; split <;> omega

theorem rawStep_bounds {p : Program} {a b : Config} {ticks : Nat}
    (hs : rawStep p a=some (b,ticks)) : b.stack.length≤a.stack.length+1 ∧ 0<ticks := by
  rcases a with ⟨h,mode,k⟩
  cases mode with
  | eval env e =>
    cases e
    case var i =>
      obtain ⟨ptr,hread,he⟩ := Option.map_eq_some_iff.mp hs
      cases he
      exact ⟨by simp,readList_positive h env i⟩
    case lit n =>
      have hp := allocate_positive h (.atom n)
      simp only [rawStep] at hs
      cases hs
      constructor <;> (try simp only [List.length_cons]) <;> omega
    all_goals simp only [rawStep] at hs; cases hs; constructor <;> (try simp only [List.length_cons]) <;> omega
  | args env es =>
    cases es <;> simp only [rawStep] at hs <;> cases hs <;> constructor <;>
      (try simp only [List.length_cons]) <;> omega
  | retArgs args =>
    cases k with
    | nil => simp [rawStep] at hs
    | cons f k =>
      cases f
      case call label =>
        obtain ⟨body,hlookup,he⟩ := Option.map_eq_some_iff.mp hs
        cases he
        constructor <;> (try simp only [List.length_cons]) <;> omega
      all_goals (simp only [rawStep] at hs <;> cases hs <;> constructor <;>
        (try simp only [List.length_cons]) <;> omega)
  | ret ptr =>
    cases k with
    | nil => simp [rawStep] at hs
    | cons f k =>
      cases f with
      | pairLeft right env =>
        simp only [rawStep] at hs; cases hs
        constructor <;> (try simp only [List.length_cons]) <;> omega
      | pairRight head =>
        have hp := allocate_positive h (.pair head ptr)
        simp only [rawStep] at hs; cases hs
        constructor <;> (try simp only [List.length_cons]) <;> omega
      | fst =>
        simp only [rawStep] at hs
        split at hs <;> cases hs <;> constructor <;> (try simp only [List.length_cons]) <;> omega
      | snd =>
        simp only [rawStep] at hs
        split at hs <;> cases hs <;> constructor <;> (try simp only [List.length_cons]) <;> omega
      | isnil =>
        simp only [rawStep] at hs
        split at hs <;> cases hs <;> constructor <;> (try simp only [List.length_cons]) <;> omega
      | binLeft op right env =>
        simp only [rawStep] at hs; cases hs
        constructor <;> (try simp only [List.length_cons]) <;> omega
      | binRight op first =>
        simp only [rawStep] at hs
        split at hs <;> cases hs <;> constructor <;> (try simp only [List.length_cons]) <;>
          (try unfold scalarCost) <;> omega
      | ite yes no env =>
        simp only [rawStep] at hs
        split at hs
        · split at hs <;> cases hs <;> constructor <;> (try simp only [List.length_cons]) <;> omega
        · cases hs
      | letE body env =>
        simp only [rawStep] at hs; cases hs
        constructor <;> (try simp only [List.length_cons]) <;> omega
      | argsHead es env =>
        simp only [rawStep] at hs; cases hs
        constructor <;> (try simp only [List.length_cons]) <;> omega
      | argsTail head => simp [rawStep] at hs
      | call label => simp [rawStep] at hs

theorem rawStep_stack_growth {p : Program} {a b : Config} {ticks : Nat}
    (h : rawStep p a=some (b,ticks)) : b.stack.length≤a.stack.length+1 := (rawStep_bounds h).1

theorem rawStep_positive {p : Program} {a b : Config} {ticks : Nat}
    (h : rawStep p a=some (b,ticks)) : 0<ticks := (rawStep_bounds h).2

theorem rawRuns_stack_bound {p : Program} {a b : Config} {ticks : Nat}
    (h : RawRuns p ticks a b) : b.stack.length≤a.stack.length+ticks := by
  induction h with
  | refl => omega
  | next hs ht ih =>
    have hstep := rawStep_stack_growth hs
    have hpos := rawStep_positive hs
    omega

end SmallDiameterColoring.SIM14.HeapControl14
