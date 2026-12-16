import SmallDiameterColoring.C65SamplingChildren19
import SmallDiameterColoring.C65SamplingGuards19
import SmallDiameterColoring.C65Representation18

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 Sampling Survival Controller18
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Every attempted node pays its guards, including rejected leaves. -/
def growC19 {n : Nat} (G : EGraph n) (initial : State n) (rows : List (Route n × Nat)) :
    Nat → State n → Costed.Run (PhaseTree18 n)
  | fuel,current =>
    let rejected:=reject19 current
    if rejected.1 then (.rejected current,rejected.2+1) else
    let exited:=exit19 initial current
    if exited.1 then (.exit current,rejected.2+exited.2+2) else
    match fuel with
    | 0 => (.exit current,rejected.2+exited.2+2)
    | k+1 =>
      let selected:=selectRows19 G initial current rows
      match selected.1 with
      | none => (.exit current,rejected.2+exited.2+selected.2+3)
      | some (v,c) =>
        let short:=shortChild19 G current v c
        let long:=longChild19 G current v c
        let left:=growC19 G initial rows k short.1
        let right:=growC19 G initial rows k long.1
        (.step current v c left.1 right.1,
          rejected.2+exited.2+selected.2+short.2+long.2+left.2+right.2+6)

theorem grow_value19 {n : Nat} (G : EGraph n) (initial : State n) (rows : List (Route n × Nat))
    (P : Finset (Route n)) (rep : RowsRepresent19 G initial rows P)
    (subset : ∀r∈P,r∈selectedPaths G initial) (fuel : Nat) (current : State n) :
    (growC19 G initial rows fuel current).1=grow18 G initial P fuel current := by
  induction fuel generalizing current with
  | zero =>
    rw [growC19,grow18]
    dsimp only
    rw [reject_value19,exit_value19]
    split <;> try rfl
    split <;> rfl
  | succ k ih =>
    rw [growC19,grow18]
    dsimp only
    rw [reject_value19,exit_value19]
    split <;> try rfl
    split <;> try rfl
    rw [select_rows_value19 G initial current rows P rep subset]
    cases h:select18 G initial current P with
    | none => rfl
    | some vc =>
      rcases vc with ⟨v,c⟩
      dsimp only
      rw [ih,ih,short_child_value19,long_child_value19]

theorem select_budget_current_mono19 (n N L0 L L' e k B : Nat) (hl : L≤L') :
    selectRowsBudget19 n N L0 L e k B≤selectRowsBudget19 n N L0 L' e k B := by
  unfold selectRowsBudget19 liveBudget19 targetsBudget19 targetTestBudget19 chooseColorBudget19
    servesCountBudget19 ternaryBudget19 Ordinary19.servesBudget19 Ordinary19.servesTwoBudget19
    Ordinary19.hit3Budget19 Ordinary19.binaryPath2Budget19 Ordinary19.binary3PathBudget19
    Ordinary19.favorableBudget19 Ordinary19.exactTwoBudget19
  gcongr

def growNodeBudget19 (n N L0 e k B : Nat) : Nat := rejectBudget19 n (3*N)+exitBudget19 n L0 (3*N)+
  selectRowsBudget19 n N L0 (3*N) e k B+2*childrenBudget19 N+6

theorem grow_node_prices19 {n N : Nat} (G : EGraph n) (initial current : State n)
    (rows : List (Route n × Nat)) (B : Nat) (hn : n≤N) (hs : current.length≤3*N)
    (bits : (rows.map Prod.snd).sum≤2^B) :
    (reject19 current).2+(exit19 initial current).2+(selectRows19 G initial current rows).2+2*childrenBudget19 N+6≤
      growNodeBudget19 n N initial.length G.edges.length rows.length B := by
  have reject : (reject19 current).2≤rejectBudget19 n (3*N) := (reject_bound19 current).trans (by
    unfold rejectBudget19 ternaryBudget19; gcongr)
  have exited : (exit19 initial current).2≤exitBudget19 n initial.length (3*N) := (exit_bound19 initial current).trans (by
    unfold exitBudget19 lostBudget19 ternaryBudget19; gcongr)
  have selected := (select_rows_bound19 G initial current rows B hn bits).trans
    (select_budget_current_mono19 n N initial.length current.length (3*N) G.edges.length rows.length B hs)
  unfold growNodeBudget19
  omega

/-- A source-level operational counter bound for every address, not only surviving exits.
    The whole recursive loop is not asserted to have a single RAM Eval derivation here. -/
theorem grow_address_cost19 {n N : Nat} (G : EGraph n) (initial : State n)
    (rows : List (Route n × Nat)) (B : Nat) (hn : n≤N) (he : G.edges.length≤N*N)
    (bits : (rows.map Prod.snd).sum≤2^B) (fuel : Nat) (current : State n) (hs : current.length≤3*N) :
    (growC19 G initial rows fuel current).2≤
      growNodeBudget19 n N initial.length G.edges.length rows.length B *
        (growC19 G initial rows fuel current).1.addresses.length := by
  induction fuel generalizing current with
  | zero =>
    have prices:=grow_node_prices19 G initial current rows B hn hs bits
    rw [growC19]
    dsimp only
    split <;> try (simp only [PhaseTree18.addresses,List.length_singleton,Nat.mul_one]; omega)
    split <;> simp only [PhaseTree18.addresses,List.length_singleton,Nat.mul_one] <;> omega
  | succ k ih =>
    have prices:=grow_node_prices19 G initial current rows B hn hs bits
    rw [growC19]
    dsimp only
    split <;> try (simp only [PhaseTree18.addresses,List.length_singleton,Nat.mul_one]; omega)
    split <;> try (simp only [PhaseTree18.addresses,List.length_singleton,Nat.mul_one]; omega)
    cases h:(selectRows19 G initial current rows).1 with
    | none => simp only [PhaseTree18.addresses,List.length_singleton,Nat.mul_one]; omega
    | some vc =>
      rcases vc with ⟨v,c⟩
      dsimp only
      have sl : (shortChild19 G current v c).1.length≤3*N := by
        rw [short_child_value19]
        exact (Solver18.short_child_length18 G current v c).trans hs
      have ll : (longChild19 G current v c).1.length≤3*N := by
        rw [long_child_value19]
        exact (Solver18.child_length18 G current v c).trans hs
      have left:=ih (shortChild19 G current v c).1 sl
      have right:=ih (longChild19 G current v c).1 ll
      have short:=short_child_bound19 G current v c hn hs he
      have long:=long_child_bound19 G current v c hn hs he
      simp only [PhaseTree18.addresses,List.length_cons,List.length_append,List.length_map]
      nlinarith [prices]

end SmallDiameterColoring.D3C65.SamplingCost19
