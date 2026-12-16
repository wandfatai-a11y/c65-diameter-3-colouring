import SmallDiameterColoring.CodePool14
import SmallDiameterColoring.HeapControlMachine14

namespace SmallDiameterColoring.SIM14.HeapControl14.CodeInvariant14

open HeapControl14

def ModeValid (p : Program) (entry : Expr) : Mode → Prop
  | .eval _ e => e∈Code.pool p entry
  | .args _ es => es∈Code.listPool p entry
  | _ => True

def FrameValid (p : Program) (entry : Expr) : Frame → Prop
  | .pairLeft e _ | .binLeft _ e _ | .letE e _ => e∈Code.pool p entry
  | .ite yes no _ => yes∈Code.pool p entry ∧ no∈Code.pool p entry
  | .argsHead es _ => es∈Code.listPool p entry
  | .call label => label∈Code.labelPool p entry
  | _ => True

def Valid (p : Program) (entry : Expr) (cfg : Config) : Prop :=
  ModeValid p entry cfg.mode ∧ ∀ f∈cfg.stack,FrameValid p entry f

theorem stack_cons {p : Program} {entry : Expr} {f : Frame} {k : List Frame}
    (hf : FrameValid p entry f) (hk : ∀ x∈k,FrameValid p entry x) :
    ∀ x∈f::k,FrameValid p entry x := by
  intro x hx
  rcases List.mem_cons.mp hx with he | ht
  · rw [he]; exact hf
  · exact hk x ht

theorem rawStep_valid {p : Program} {entry : Expr} {a b : Config} {ticks : Nat}
    (hs : rawStep p a=some (b,ticks)) (ha : Valid p entry a) : Valid p entry b := by
  rcases a with ⟨h,mode,k⟩
  rcases ha with ⟨hm,hk⟩
  cases mode with
  | eval env e =>
    have he : e∈Code.pool p entry := hm
    have hchild := Code.pool_closed p entry e he
    cases e with
    | var i =>
      obtain ⟨ptr,hread,heq⟩ := Option.map_eq_some_iff.mp hs
      cases heq
      exact ⟨True.intro,hk⟩
    | lit n => simp only [rawStep] at hs; cases hs; exact ⟨True.intro,hk⟩
    | nil => simp only [rawStep] at hs; cases hs; exact ⟨True.intro,hk⟩
    | pair a b =>
      have hA := hchild a (by simp [Code.children])
      have hB := hchild b (by simp [Code.children])
      simp only [rawStep] at hs; cases hs
      exact ⟨hA,stack_cons hB hk⟩
    | fst e =>
      have hE := hchild e (by simp [Code.children])
      simp only [rawStep] at hs; cases hs
      exact ⟨hE,stack_cons True.intro hk⟩
    | snd e =>
      have hE := hchild e (by simp [Code.children])
      simp only [rawStep] at hs; cases hs
      exact ⟨hE,stack_cons True.intro hk⟩
    | isnil e =>
      have hE := hchild e (by simp [Code.children])
      simp only [rawStep] at hs; cases hs
      exact ⟨hE,stack_cons True.intro hk⟩
    | bin op a b =>
      have hA := hchild a (by simp [Code.children])
      have hB := hchild b (by simp [Code.children])
      simp only [rawStep] at hs; cases hs
      exact ⟨hA,stack_cons hB hk⟩
    | ite c yes no =>
      have hC := hchild c (by simp [Code.children])
      have hY := hchild yes (by simp [Code.children])
      have hN := hchild no (by simp [Code.children])
      simp only [rawStep] at hs; cases hs
      exact ⟨hC,stack_cons ⟨hY,hN⟩ hk⟩
    | letE e body =>
      have hE := hchild e (by simp [Code.children])
      have hB := hchild body (by simp [Code.children])
      simp only [rawStep] at hs; cases hs
      exact ⟨hE,stack_cons hB hk⟩
    | call label es =>
      have hArgs := Code.arguments_mem_listPool he
      have hLabel := Code.call_label_mem he
      simp only [rawStep] at hs; cases hs
      exact ⟨hArgs,stack_cons hLabel hk⟩
  | args env es =>
    cases es with
    | nil => simp only [rawStep] at hs; cases hs; exact ⟨True.intro,hk⟩
    | cons e es =>
      have hE := Code.argument_mem_pool hm (show e∈e::es by simp)
      have hTail : es∈Code.listPool p entry := Code.listPool_tail hm
      simp only [rawStep] at hs; cases hs
      exact ⟨hE,stack_cons hTail hk⟩
  | retArgs args =>
    cases k with
    | nil => simp [rawStep] at hs
    | cons f k =>
      have hf := hk f (by simp)
      have ht : ∀ x∈k,FrameValid p entry x := fun x hx => hk x (by simp [hx])
      cases f
      case call label =>
        obtain ⟨body,hlookup,heq⟩ := Option.map_eq_some_iff.mp hs
        cases heq
        exact ⟨Code.lookup_mem_pool entry hlookup,ht⟩
      case argsTail head =>
        simp only [rawStep] at hs; cases hs
        exact ⟨True.intro,ht⟩
      all_goals simp [rawStep] at hs
  | ret ptr =>
    cases k with
    | nil => simp [rawStep] at hs
    | cons f k =>
      have hf := hk f (by simp)
      have ht : ∀ x∈k,FrameValid p entry x := fun x hx => hk x (by simp [hx])
      cases f with
      | pairLeft right env =>
        simp only [rawStep] at hs; cases hs
        exact ⟨hf,stack_cons True.intro ht⟩
      | pairRight head =>
        simp only [rawStep] at hs; cases hs
        exact ⟨True.intro,ht⟩
      | fst =>
        simp only [rawStep] at hs
        split at hs <;> cases hs <;> exact ⟨True.intro,ht⟩
      | snd =>
        simp only [rawStep] at hs
        split at hs <;> cases hs <;> exact ⟨True.intro,ht⟩
      | isnil =>
        simp only [rawStep] at hs
        split at hs <;> cases hs <;> exact ⟨True.intro,ht⟩
      | binLeft op right env =>
        simp only [rawStep] at hs; cases hs
        exact ⟨hf,stack_cons True.intro ht⟩
      | binRight op first =>
        simp only [rawStep] at hs
        split at hs <;> cases hs <;> exact ⟨True.intro,ht⟩
      | ite yes no env =>
        simp only [rawStep] at hs
        split at hs
        · split at hs
          · cases hs; exact ⟨hf.2,ht⟩
          · cases hs; exact ⟨hf.1,ht⟩
        · cases hs
      | letE body env =>
        simp only [rawStep] at hs; cases hs
        exact ⟨hf,ht⟩
      | argsHead es env =>
        simp only [rawStep] at hs; cases hs
        exact ⟨hf,stack_cons True.intro ht⟩
      | argsTail head => simp [rawStep] at hs
      | call label => simp [rawStep] at hs

theorem step_valid {p : Program} {entry : Expr} {cw ticks : Nat} {a b : Config}
    (hs : step p cw a=some (b,ticks)) (ha : Valid p entry a) : Valid p entry b := by
  obtain ⟨pair,hraw,hpair⟩ := Option.map_eq_some_iff.mp hs
  rcases pair with ⟨next,charge⟩
  have he : next=b := congrArg Prod.fst hpair
  cases he
  exact rawStep_valid hraw ha

theorem runs_valid {p : Program} {entry : Expr} {cw ticks : Nat} {a b : Config}
    (run : Runs p cw ticks a b) (ha : Valid p entry a) : Valid p entry b := by
  induction run with
  | refl => exact ha
  | next hs ht ih => exact ih (step_valid hs ha)

theorem reachable_code_valid {p : Program} {entry : Expr} {cw ticks : Nat}
    {h : CommonMemory14.Heap} {env : Nat} {final : Config}
    (run : Runs p cw ticks ⟨h,.eval env entry,[]⟩ final) : Valid p entry final := by
  exact runs_valid run ⟨Code.entry_mem_pool p entry,by simp⟩

end SmallDiameterColoring.SIM14.HeapControl14.CodeInvariant14
