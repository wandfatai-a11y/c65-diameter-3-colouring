import SmallDiameterColoring.HeapMachineTheorem14

namespace SmallDiameterColoring.SIM23
open SIM14 (Program evalOp)
open SIM14.HeapControl14 CommonMemory14

theorem priced_step {p : Program} {cw charge : Nat} {a b : Config}
    (run : step p cw a = some (b,charge)) :
    ∃ raw, rawStep p a = some (b,raw) ∧ 0 < charge ∧
      charge = raw + saveCost cw a b := by
  obtain ⟨⟨next, raw⟩, found, mapped⟩ := Option.map_eq_some_iff.mp run
  simp only [Prod.mk.injEq] at mapped
  obtain ⟨rfl, rfl⟩ := mapped
  exact ⟨raw, found, by have := rawStep_positive found; omega, rfl⟩

theorem priced_data_step {p : Program} {cw charge : Nat} {a b : Config}
    (run : step p cw a = some (b,charge)) : dataStep p a = some b := by
  rw [← step_erases_observer p cw a, run]
  rfl

-- An executable fuel observer for the exact runtime transition. One unit here
-- counts a dataStep, with no claim that dataStep itself is a binary instruction.
def runFuel (p : Program) : Nat → Config → Config
  | 0, cfg => cfg
  | fuel + 1, cfg =>
    match dataStep p cfg with
    | none => cfg
    | some next => runFuel p fuel next

theorem runFuel_of_priced_halt {p : Program} {cw charge : Nat} {a b : Config}
    (run : Runs p cw charge a b) (stop : dataStep p b = none) (fuel : Nat)
    (enough : charge ≤ fuel) : runFuel p fuel a = b := by
  induction run generalizing fuel with
  | refl a => cases fuel <;> simp [runFuel, stop]
  | @next a next b localCharge rest transition tail ih =>
    obtain ⟨_, _, positive, _⟩ := priced_step transition
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [runFuel, priced_data_step transition]
      exact ih stop fuel (by omega)

theorem bits_allocate_growth (h : Heap) (c : Cell) :
    bits (allocate h c).memory ≤ bits h + (allocate h c).cost := by
  induction h with
  | nil => simp [allocate, bits]; omega
  | cons head tail ih =>
    simp only [allocate, bits_cons]
    omega

theorem raw_heap_bits {p : Program} {a b : Config} {raw : Nat}
    (run : rawStep p a = some (b,raw)) : bits b.heap ≤ bits a.heap + raw := by
  rcases a with ⟨h, mode, stack⟩
  cases mode with
  | eval env expr =>
    cases expr
    case var idx =>
      obtain ⟨ptr, _, eq⟩ := Option.map_eq_some_iff.mp run
      cases eq
      exact Nat.le_add_right _ _
    case lit n =>
      cases run
      exact bits_allocate_growth h (.atom n)
    all_goals (cases run; exact Nat.le_add_right _ _)
  | args env exprs =>
    cases exprs <;> cases run <;> exact Nat.le_add_right _ _
  | retArgs ptr =>
    cases stack with
    | nil => contradiction
    | cons frame rest =>
      cases frame
      case argsTail head =>
        cases run
        exact (bits_allocate_growth h (.pair head ptr)).trans (by dsimp only; omega)
      case call label =>
        obtain ⟨body, _, eq⟩ := Option.map_eq_some_iff.mp run
        cases eq
        exact Nat.le_add_right _ _
      all_goals contradiction
  | ret ptr =>
    cases stack with
    | nil => contradiction
    | cons frame rest =>
      cases frame
      case pairRight head =>
        cases run
        exact bits_allocate_growth h (.pair head ptr)
      case letE body env =>
        cases run
        exact (bits_allocate_growth h (.pair ptr env)).trans (by dsimp only; omega)
      case isnil =>
        simp only [rawStep] at run
        split at run
        · cases run
          exact (bits_allocate_growth h (.atom 1)).trans (by dsimp only; omega)
        · cases run
          exact (bits_allocate_growth h (.atom 0)).trans (by dsimp only; omega)
      case binRight op first =>
        simp only [rawStep] at run
        split at run
        · rename_i x y hx hy
          cases run
          exact (bits_allocate_growth h (.atom (evalOp op x y))).trans (by dsimp only; omega)
        · contradiction
      case fst =>
        simp only [rawStep] at run
        split at run <;> cases run
        exact Nat.le_add_right _ _
      case snd =>
        simp only [rawStep] at run
        split at run <;> cases run
        exact Nat.le_add_right _ _
      case ite yes no env =>
        simp only [rawStep] at run
        split at run
        · split at run <;> cases run <;> exact Nat.le_add_right _ _
        · contradiction
      all_goals first | contradiction | (cases run; exact Nat.le_add_right _ _)

theorem priced_run_heap_bits {p : Program} {cw charge : Nat} {a b : Config}
    (run : Runs p cw charge a b) : bits b.heap ≤ bits a.heap + charge := by
  induction run with
  | refl => omega
  | next step _ ih =>
    obtain ⟨raw, hraw, _, eq⟩ := priced_step step
    have := raw_heap_bits hraw
    omega

theorem priced_run_heap_word {p : Program} {cw charge : Nat} {a b : Config}
    (run : Runs p cw charge a b) : (heapWord b.heap).length ≤ 6*(bits a.heap+charge) :=
  (heapWord_length b.heap).trans (Nat.mul_le_mul_left 6 (priced_run_heap_bits run))

-- The proof charges a local simulator against the one global sum of RAM
-- tariffs. The transition relation and the local compiler are parameters.
inductive Counted {State : Type} (step : State → State → Prop) : Nat → State → State → Prop
  | zero (s) : Counted step 0 s s
  | next {a b z n} : step a b → Counted step n b z → Counted step (n+1) a z

theorem Counted.compose {State : Type} {S : State → State → Prop}
    {a b z : State} {u v : Nat} (left : Counted S u a b) (right : Counted S v b z) :
    Counted S (u+v) a z := by
  induction left with
  | zero => simpa using right
  | next h _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Counted.next h (ih right)

theorem priced_run_simulation_sum {State : Type} {S : State → State → Prop}
    {R : Config → State → Prop} {p : Program} {cw charge : Nat} {a b : Config}
    (run : Runs p cw charge a b) (M : Nat)
    (localSimulation : ∀ {src dst c} {initial : State},
      step p cw src = some (dst,c) → R src initial →
      ∃ final ticks, R dst final ∧ Counted S ticks initial final ∧ ticks ≤ M*c)
    {initial : State} (encoded : R a initial) :
    ∃ final ticks, R b final ∧ Counted S ticks initial final ∧ ticks ≤ M*charge := by
  induction run generalizing initial with
  | refl => exact ⟨initial,0,encoded,.zero _,by simp⟩
  | next hs _ ih =>
    obtain ⟨middle, u, hm, left, ub⟩ := localSimulation hs encoded
    obtain ⟨final, v, hf, right, vb⟩ := ih hm
    exact ⟨final,u+v,hf,left.compose right,by rw [Nat.mul_add]; omega⟩

-- Only reachable prefixes require a proof of correct local execution. All
-- calls share the same cap Q, and the priced run charges their sum once.
theorem priced_run_simulation_prefix {State : Type} {S : State → State → Prop}
    {R : Config → State → Prop} {p : Program} {cw charge : Nat} {a b : Config}
    (run : Runs p cw charge a b) (L A k : Nat)
    (localSimulation : ∀ {src dst spent c} {initial : State},
      Runs p cw spent a src → spent+c ≤ charge → step p cw src = some (dst,c) →
      R src initial → ∃ final ticks,
        R dst final ∧ Counted S ticks initial final ∧ ticks ≤ (A*(charge+L+1)^k)*c)
    {initial : State} (encoded : R a initial) :
    ∃ final ticks, R b final ∧ Counted S ticks initial final ∧ ticks ≤ A*(charge+L+1)^(k+1) := by
  let M := A*(charge+L+1)^k
  have extend {src dst : Config} {remaining : Nat}
      (tail : Runs p cw remaining src dst) :
      ∀ {time : Nat} {initial : State}, R src initial → Runs p cw time a src →
        time+remaining ≤ charge →
        ∃ final ticks, R dst final ∧ Counted S ticks initial final ∧ ticks ≤ M*remaining := by
    induction tail with
    | refl => exact fun h _ _ => ⟨_,0,h,.zero _,by simp⟩
    | @next src middle dst c rest hs ht ih =>
      intro time current rep pre room
      obtain ⟨mid,u,hm,firstRun,ucost⟩ := localSimulation pre (by omega) hs rep
      have nextPrefix := runs_trans pre (show Runs p cw c src middle from by
        simpa only [Nat.add_zero] using Runs.next hs (Runs.refl middle))
      obtain ⟨last,v,hl,tailRun,vcost⟩ := ih hm nextPrefix (by omega)
      exact ⟨last,u+v,hl,firstRun.compose tailRun,by change u≤M*c at ucost; rw [Nat.mul_add]; omega⟩
  obtain ⟨final,ticks,hf,execution,bound⟩ := extend run encoded (.refl a) (by simp)
  refine ⟨final,ticks,hf,execution,bound.trans ?_⟩
  rw [pow_succ, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms runFuel_of_priced_halt
#print axioms priced_run_heap_word
#print axioms priced_run_simulation_sum
#print axioms priced_run_simulation_prefix
end SmallDiameterColoring.SIM23
