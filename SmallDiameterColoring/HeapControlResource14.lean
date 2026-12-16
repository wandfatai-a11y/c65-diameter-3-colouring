import SmallDiameterColoring.HeapControlBounds14

namespace SmallDiameterColoring.SIM14.HeapControl14

open CommonMemory14

theorem indexTariff_ge_size (n : Nat) : n.size≤ indexTariff n := by
  have hp : n.size+2≤(n.size+2)^3 := Nat.le_pow (by decide)
  unfold indexTariff
  omega

theorem allocate_address_size (h : Heap) (c : Cell) : (allocate h c).address.size≤(allocate h c).cost := by
  cases h with
  | nil =>
    have hs := pointer_size_le_self 1
    simp only [allocate]
    omega
  | cons head tail =>
    have hs := indexTariff_ge_size ((allocate tail c).address+1)
    simp only [allocate]
    omega

theorem readAt_cell_bits {h : Heap} {k : Nat} {c : Cell} (hr : (readAt h k).1=some c) :
    c.bits≤(readAt h k).2 := by
  induction h generalizing k with
  | nil => simp [readAt] at hr
  | cons head tail ih =>
    cases k with
    | zero => simp only [readAt,Option.some.injEq] at hr; subst c; simp [readAt]
    | succ k =>
      have ht := ih (k := k) (by simpa [readAt] using hr)
      simp only [readAt]
      omega

theorem read_cell_bits {h : Heap} {ptr : Nat} {c : Cell} (hr : (CommonMemory14.read h ptr).1=some c) :
    c.bits≤(CommonMemory14.read h ptr).2 := by
  cases ptr with
  | zero => simp [CommonMemory14.read] at hr
  | succ ptr => exact readAt_cell_bits hr

theorem listRead_output_size {h : Heap} {ptr index out ticks : Nat}
    (hr : ListRead h ptr index out ticks) : out.size≤ticks := by
  induction hr with
  | here hpair => have hb := read_cell_bits hpair; simp only [Cell.bits] at hb; omega
  | next hpair ht ih => omega

theorem readList_success_trace {h : Heap} {ptr index out : Nat}
    (hr : (readList h ptr index).1=some out) : ListRead h ptr index out (readList h ptr index).2 := by
  induction index generalizing ptr with
  | zero =>
    simp only [readList] at hr ⊢
    split at hr
    · rename_i a b hh
      have he : a=out := Option.some.inj hr
      subst out
      exact .here hh
    · contradiction
  | succ index ih =>
    simp only [readList] at hr ⊢
    split at hr
    · rename_i a b hh
      have ht := ih hr
      simpa only [hh] using ListRead.next hh ht
    · contradiction

theorem readList_output_size {h : Heap} {ptr index out : Nat}
    (hr : (readList h ptr index).1=some out) : out.size≤(readList h ptr index).2 :=
  listRead_output_size (readList_success_trace hr)

def WidthBound (B : Nat) (cfg : Config) : Prop :=
  cfg.mode.width≤B ∧ ∀ f∈cfg.stack, f.width≤B

theorem widthBound_mono {B C : Nat} {cfg : Config} (h : WidthBound B cfg) (hBC : B≤C) :
    WidthBound C cfg := ⟨h.1.trans hBC,fun f hf => (h.2 f hf).trans hBC⟩

theorem rawStep_width {p : Program} {a b : Config} {cost B : Nat}
    (hs : rawStep p a=some (b,cost)) (hw : WidthBound B a) : WidthBound (B+cost) b := by
  rcases a with ⟨h,mode,k⟩
  rcases hw with ⟨hm,hk⟩
  have old : ∀ f∈k, f.width≤B+cost := by intro f hf; have hh := hk f hf; omega
  cases mode with
  | eval env e =>
    have he : env.size≤B := hm
    cases e
    case var i =>
      obtain ⟨ptr,hread,hEq⟩ := Option.map_eq_some_iff.mp hs
      cases hEq
      have hp : ptr.size≤(readList h env i).2 := by simpa using (readList_output_size hread)
      exact ⟨by change ptr.size≤B+(readList h env i).2; omega,by intro f hf; have hh := hk f hf; omega⟩
    case lit n =>
      simp only [rawStep] at hs
      cases hs
      have hp := allocate_address_size h (.atom n)
      exact ⟨by simp only [Mode.width]; omega,by intro f hf; have hh := hk f hf; omega⟩
    case nil =>
      simp only [rawStep] at hs
      cases hs
      exact ⟨by simpa only [Mode.width] using (pointer_size_le_self 0).trans (by omega),
        by intro f hf; have hh := hk f hf; omega⟩
    all_goals
      simp only [rawStep] at hs
      cases hs
      constructor
      · simp only [Mode.width]; omega
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · simp only [Frame.width]; omega
        · have hh := hk f hf; omega
  | args env es =>
    have he : env.size≤B := hm
    cases es with
    | nil =>
      simp only [rawStep] at hs
      cases hs
      exact ⟨by simpa only [Mode.width] using (pointer_size_le_self 0).trans (by omega),
        by intro f hf; have hh := hk f hf; omega⟩
    | cons e es =>
      simp only [rawStep] at hs
      cases hs
      constructor
      · simp only [Mode.width]; omega
      · intro f hf; rcases List.mem_cons.mp hf with rfl | hf
        · simp only [Frame.width]; omega
        · have hh := hk f hf; omega
  | retArgs args =>
    have ha : args.size≤B := hm
    cases k with
    | nil => simp [rawStep] at hs
    | cons f rest =>
      have hf : f.width≤B := hk f (by simp)
      have ht : ∀ g∈rest, g.width≤B := by intro g hg; exact hk g (by simp [hg])
      cases f
      case argsTail head =>
        simp only [rawStep] at hs
        cases hs
        have hp := allocate_address_size h (.pair head args)
        exact ⟨by simp only [Mode.width]; omega,by intro g hg; have hh := ht g hg; omega⟩
      case call label =>
        obtain ⟨body,hlook,hEq⟩ := Option.map_eq_some_iff.mp hs
        cases hEq
        exact ⟨by simp only [Mode.width]; omega,by intro g hg; have hh := ht g hg; omega⟩
      all_goals simp [rawStep] at hs
  | ret ptr =>
    have hp : ptr.size≤B := hm
    cases k with
    | nil => simp [rawStep] at hs
    | cons f rest =>
      have hf : f.width≤B := hk f (by simp)
      have ht : ∀ g∈rest, g.width≤B := by intro g hg; exact hk g (by simp [hg])
      cases f with
      | pairLeft right env =>
        simp only [rawStep] at hs; cases hs
        constructor
        · simp only [Mode.width,Frame.width] at *; omega
        · intro g hg; rcases List.mem_cons.mp hg with rfl | hg
          · simp only [Frame.width]; omega
          · have hh := ht g hg; omega
      | pairRight head =>
        simp only [rawStep] at hs; cases hs
        have hn := allocate_address_size h (.pair head ptr)
        exact ⟨by simp only [Mode.width]; omega,by intro g hg; have hh := ht g hg; omega⟩
      | fst =>
        simp only [rawStep] at hs
        split at hs
        · rename_i x y hh
          cases hs
          have hb := read_cell_bits hh
          simp only [Cell.bits] at hb
          exact ⟨by simp only [Mode.width]; omega,by intro g hg; have hh := ht g hg; omega⟩
        · contradiction
      | snd =>
        simp only [rawStep] at hs
        split at hs
        · rename_i x y hh
          cases hs
          have hb := read_cell_bits hh
          simp only [Cell.bits] at hb
          exact ⟨by simp only [Mode.width]; omega,by intro g hg; have hh := ht g hg; omega⟩
        · contradiction
      | isnil =>
        simp only [rawStep] at hs
        split at hs
        · cases hs
          have hn := allocate_address_size h (.atom 1)
          exact ⟨by simp only [Mode.width]; omega,by intro g hg; have hh := ht g hg; omega⟩
        · cases hs
          have hn := allocate_address_size h (.atom 0)
          exact ⟨by simp only [Mode.width]; omega,by intro g hg; have hh := ht g hg; omega⟩
      | binLeft op right env =>
        simp only [rawStep] at hs; cases hs
        constructor
        · simp only [Mode.width,Frame.width] at *; omega
        · intro g hg; rcases List.mem_cons.mp hg with rfl | hg
          · simp only [Frame.width]; omega
          · have hh := ht g hg; omega
      | binRight op first =>
        simp only [rawStep] at hs
        split at hs
        · rename_i x y hx hy
          cases hs
          have hn := allocate_address_size h (.atom (evalOp op x y))
          exact ⟨by simp only [Mode.width]; omega,by intro g hg; have hh := ht g hg; omega⟩
        · contradiction
      | ite yes no env =>
        simp only [rawStep] at hs
        split at hs
        · split at hs <;> cases hs
          all_goals exact ⟨by simp only [Mode.width,Frame.width] at *; omega,
            by intro g hg; have hh := ht g hg; omega⟩
        · contradiction
      | letE body env =>
        simp only [rawStep] at hs; cases hs
        have hn := allocate_address_size h (.pair ptr env)
        exact ⟨by simp only [Mode.width]; omega,by intro g hg; have hh := ht g hg; omega⟩
      | argsHead es env =>
        simp only [rawStep] at hs; cases hs
        constructor
        · simp only [Mode.width,Frame.width] at *; omega
        · intro g hg; rcases List.mem_cons.mp hg with rfl | hg
          · simp only [Frame.width]; omega
          · have hh := ht g hg; omega
      | argsTail head => simp [rawStep] at hs
      | call label => simp [rawStep] at hs

theorem frame_bits_bound (cw B : Nat) (f : Frame) (hf : f.width≤B) :
    f.bits cw≤2*cw+B+8 := by
  cases f <;> simp only [Frame.bits,Frame.width] at * <;> omega

theorem mode_bits_bound (cw B : Nat) (m : Mode) (hm : m.width≤B) : m.bits cw≤cw+B+8 := by
  cases m <;> simp only [Mode.bits,Mode.width] at * <;> omega

theorem stack_bits_bound (cw B : Nat) (k : List Frame) (hk : ∀ f∈k, f.width≤B) :
    stackBits cw k≤k.length*(2*cw+B+8)+1 := by
  induction k with
  | nil => simp [stackBits]
  | cons f rest ih =>
    have hf := frame_bits_bound cw B f (hk f (by simp))
    have ht := ih (by intro g hg; exact hk g (by simp [hg]))
    simp only [stackBits,List.map_cons,List.sum_cons,List.length_cons] at ht ⊢
    nlinarith

def copyBudget (M : Nat) : Nat := 128*(M+3)^4

theorem saveCost_bound {cw M : Nat} {a b : Config} (ha : WidthBound M a) (hb : WidthBound M b)
    (hla : a.stack.length≤M) (hlb : b.stack.length≤M) (hcw : cw≤M) :
    saveCost cw a b≤copyBudget M := by
  let K := M+3
  have hK : 1≤K := by dsimp [K]; omega
  have hma := mode_bits_bound cw M a.mode ha.1
  have hmb := mode_bits_bound cw M b.mode hb.1
  have hsa := stack_bits_bound cw M a.stack ha.2
  have hsb := stack_bits_bound cw M b.stack hb.2
  have hpa := Nat.mul_le_mul_right (2*cw+M+8) hla
  have hpb := Nat.mul_le_mul_right (2*cw+M+8) hlb
  have hia := indexTariff_mono hla
  have hib := indexTariff_mono hlb
  have hs := pointer_size_le_self M
  have hI : indexTariff M≤16*K^3 := by
    unfold indexTariff
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (show M.size+2≤K by dsimp [K]; omega) _)
  have hmc := Nat.mul_le_mul_left M (show 2*cw+M+8≤3*M+8 by omega)
  have hA : saveCost cw a b≤32*K^3+6*K^2+20*K+19 := by
    have hlin : M≤K := by dsimp [K]; omega
    have hm2 := Nat.mul_le_mul hlin hlin
    unfold saveCost
    nlinarith
  have h₃ := pow_le_pow_right₀ hK (by decide : 3≤4)
  have h₂ := pow_le_pow_right₀ hK (by decide : 2≤4)
  have h₁ : K≤K^4 := by simpa using (pow_le_pow_right₀ hK (by decide : 1≤4))
  have h₀ : 1≤K^4 := one_le_pow₀ hK
  unfold copyBudget
  change saveCost cw a b≤128*K^4
  nlinarith

theorem lift_raw_capped {p : Program} {cw total : Nat} {a b : Config}
    (run : RawRuns p total a b) (B M : Nat) (hw : WidthBound B a)
    (room : B+a.stack.length+2*total+cw+16≤M) :
    ∃ charge, Runs p cw charge a b ∧ charge≤total*(copyBudget M+1) := by
  induction run generalizing B with
  | refl => exact ⟨0,.refl _,by simp⟩
  | @next a b final c t hs ht ih =>
    have hp := rawStep_positive hs
    have hstack := rawStep_stack_growth hs
    have hnext := rawStep_width hs hw
    have room' : (B+c)+b.stack.length+2*t+cw+16≤M := by omega
    obtain ⟨ct,rt,bt⟩ := ih (B+c) hnext room'
    have hbB : B≤M := by omega
    have hnB : B+c≤M := by omega
    have hsave := saveCost_bound (cw := cw) (M := M) (widthBound_mono hw hbB)
      (widthBound_mono hnext hnB) (by omega) (by omega) (by omega)
    have hm := Nat.mul_le_mul_right (copyBudget M) (show 1≤c by omega)
    refine ⟨c+saveCost cw a b+ct,.next ?_ rt,?_⟩
    · simp [step,hs]
    · nlinarith

theorem lift_raw_polynomial {p : Program} {cw total : Nat} {a b : Config}
    (run : RawRuns p total a b) (B : Nat) (hw : WidthBound B a) :
    ∃ charge, Runs p cw charge a b ∧
      charge≤129*(B+a.stack.length+2*total+cw+19)^5 := by
  let M := B+a.stack.length+2*total+cw+16
  obtain ⟨charge,hr,hb⟩ := lift_raw_capped (cw := cw) run B M hw (by dsimp [M]; omega)
  have hK : 1≤M+3 := by omega
  have hp : 1≤(M+3)^4 := one_le_pow₀ hK
  have ht : total≤M+3 := by dsimp [M]; omega
  have hcoef : copyBudget M+1≤129*(M+3)^4 := by unfold copyBudget; omega
  have hm := Nat.mul_le_mul ht hcoef
  have heq : (M+3)*(129*(M+3)^4)=129*(M+3)^5 := by ring
  rw [heq] at hm
  refine ⟨charge,hr,?_⟩
  exact hb.trans (by simpa [M,Nat.mul_comm] using hm)

end SmallDiameterColoring.SIM14.HeapControl14
