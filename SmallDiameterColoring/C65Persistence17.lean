import SmallDiameterColoring.D3PathLoss12
import SmallDiameterColoring.Incidences

namespace SmallDiameterColoring.D3C65.Persistence
open Exec D3

-- A surviving guessed pin is singleton without a satisfying-colouring premise.
theorem guessed_pin_singleton {n : Nat} (initial current : State n)
    (seeds : List (Fin n)) (guess : Coloring n)
    (restrict : Restricts (sem current) (sem (pin initial seeds guess)))
    (hr : reject current=false) (x : Fin n) (hx : x∈seeds) :
    SingletonAt (sem current) x (guess x) := by
  apply singleton_of_only current x (guess x) hr
  intro c hc
  exact ((pin_sem initial seeds guess x c).mp (restrict x c hc)).2 hx

theorem marked_first_binary {n : Nat} (G : EGraph n) (initial current : State n)
    (seeds : List (Fin n)) (guess : Coloring n)
    (restrict : Restricts (sem current) (sem (pin initial seeds guess)))
    (hs : Saturated G current) (hr : reject current=false)
    (v a : Fin n) (hv : Ternary current v) (hva : G.graph.Adj v a)
    (marked : ∃ x∈seeds,G.graph.Adj x a) : Binary current a := by
  obtain ⟨x,hx,hxa⟩ := marked
  have hxpin := guessed_pin_singleton initial current seeds guess restrict hr x hx
  have notFull := saturated_no_singleton_ternary G current hs x a (guess x) hxpin hxa
  exact (adjacent_endpoint_binary_or_ternary G G (fun _ _ h => h)
    current hs hr v a hv hva).resolve_right notFull

def currentTarget {n : Nat} (current : State n) (b w : Fin n) : Fin n :=
  if Ternary current b then b else w

theorem live_target_cases {n : Nat} (G : EGraph n) (current : State n)
    (hs : Saturated G current) (hr : reject current=false)
    (v a b w : Fin n) (hv : Ternary current v) (hw : Ternary current w)
    (ha : Binary current a) (hvb : v≠b) (hvw : v≠w)
    (hva : G.graph.Adj v a) (hab : G.graph.Adj a b) (hbw : G.graph.Adj b w) :
    (Ternary current b ∧ currentTarget current b w=b ∧ BinaryPath G current v b a) ∨
    (Binary current b ∧ currentTarget current b w=w ∧ Binary3Path G current v w a b) := by
  by_cases hb : Ternary current b
  · exact Or.inl ⟨hb,by simp [currentTarget,hb],hvb.symm,hb,ha,hva,hab⟩
  · have binaryB := (adjacent_endpoint_binary_or_ternary G G (fun _ _ h => h)
      current hs hr w b hw (G.symm hbw)).resolve_right hb
    exact Or.inr ⟨binaryB,by simp [currentTarget,hb],hvw.symm,hv,hw,ha,binaryB,hva,hab,hbw⟩

theorem marked_live_route {n : Nat} (G : EGraph n) (initial current : State n)
    (seeds : List (Fin n)) (guess : Coloring n)
    (restrict : Restricts (sem current) (sem (pin initial seeds guess)))
    (hs : Saturated G current) (hr : reject current=false)
    (v a b w : Fin n) (hv : Ternary current v) (hw : Ternary current w)
    (hvb : v≠b) (hvw : v≠w) (hva : G.graph.Adj v a)
    (hab : G.graph.Adj a b) (hbw : G.graph.Adj b w)
    (marked : ∃ x∈seeds,G.graph.Adj x a) :
    Dest G current v (currentTarget current b w) ∨ Dest3 G current v (currentTarget current b w) := by
  have ha := marked_first_binary G initial current seeds guess restrict hs hr v a hv hva marked
  rcases live_target_cases G current hs hr v a b w hv hw ha hvb hvw hva hab hbw with
    ⟨_,target,path⟩ | ⟨_,target,path⟩
  · apply Or.inl
    rw [target]
    exact (dest_iff G current v b).mpr ⟨a,path⟩
  · apply Or.inr
    rw [target]
    exact ⟨a,b,path⟩

theorem target_migration {n : Nat} (before after : State n) (b w : Fin n)
    (beforeFull : Ternary before b) (afterBinary : Binary after b) :
    currentTarget before b w=b ∧ currentTarget after b w=w := by
  exact ⟨by simp [currentTarget,beforeFull],
    by simp [currentTarget,binary_not_ternary after b afterBinary]⟩

theorem binary_first_persists {n : Nat} (G : EGraph n) (before after : State n)
    (restrict : Restricts (sem after) (sem before))
    (hs : Saturated G after) (hr : reject after=false)
    (v a : Fin n) (hv : Ternary after v) (ha : Binary before a)
    (hva : G.graph.Adj v a) : Binary after a := by
  have notFull : ¬Ternary after a := by
    intro full
    exact binary_not_ternary before a ha (fun c => restrict a c (full c))
  exact (adjacent_endpoint_binary_or_ternary G G (fun _ _ h => h)
    after hs hr v a hv hva).resolve_right notFull

theorem target_never_moves_back {n : Nat} (before after : State n)
    (restrict : Restricts (sem after) (sem before)) (b w : Fin n)
    (hb : Binary before b) : currentTarget after b w=w := by
  have notFull : ¬Ternary after b := by
    intro full
    exact binary_not_ternary before b hb (fun c => restrict b c (full c))
  simp [currentTarget,notFull]

-- Coverage of the phase decision is inherited from the already checked
-- pin/delete branch; neither the pivot nor colour is supplied by a solution.
theorem phase_branch_coverage {n : Nat} (G : EGraph n) (s : State n)
    (v : Fin n) (c : Color) (f : Coloring n) :
    Valid G.graph (sem s) f ↔ Valid G.graph (sem (shortChild G s v c)) f ∨
      Valid G.graph (sem (child G s v c)) f := routing_branch_cover G s v c f

end SmallDiameterColoring.D3C65.Persistence
