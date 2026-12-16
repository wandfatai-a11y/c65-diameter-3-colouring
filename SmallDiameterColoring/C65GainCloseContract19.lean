import SmallDiameterColoring.C65GainCandidatesRAM19

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

theorem closeRaw_tables19 {n : Nat} (s : Flat19 n) : (closeRawC19 s).1.tables=s.tables := by
  rw [closeRawC19]
  split
  · rfl
  · rename_i m hm
    exact closeRaw_tables19 (eraseC19 s m.2.2.1 m.2.2.2).1
termination_by s.domains.length
decreasing_by
  all_goals
    rw [(erase_result19 _ _ _).1]
    apply erase_decreases
    apply (decode_dom19 _ _ _).mp
    apply (findClosureMove_some _ _ ?_).2.1
    unfold findClosureMove
    rw [←find_result19]
    assumption

theorem close_tables19 {n : Nat} (s : Flat19 n) : (closeC19 s).1.tables=s.tables := by
  dsimp only [closeC19]
  rw [closeRaw_tables19]
  rfl

-- Input is the explicit physical representation. Tables are immutable and shared;
-- the output list replaces the domain field. No conversion oracle is executed.
theorem physical_close_contract19 {n : Nat} (s : Flat19 n)
    (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3)
    (hl : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n) :
    ∃out : Flat19 n, out.tables=s.tables ∧ decode19 out=close (decode19 s) ∧
      ∃ticks,Eval completeClosureProgram19 [.nat n,pairsVal s.tables,stateVal s.domains]
        completeCloseBody19 (stateVal out.domains) ticks ∧ ticks≤1000000000000*(n+3)^8 := by
  exact ⟨(closeC19 s).1,close_tables19 s,close_result19 s,complete_closure_RAM19 s bound hl ht⟩

end SmallDiameterColoring.D3C65.Gain.Physical19
