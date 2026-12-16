import SmallDiameterColoring.C65GeometryQueries20
import SmallDiameterColoring.C65LinkedCatalog20

namespace SmallDiameterColoring.D3C65.GeometryRAM20
open Exec D3 SIM14 SIM14.Propagation SIM14.Arithmetic SamplingCost19
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def degreeFactor20 (P : Program) (n : Nat) : Nat := 10000000*(P.length+1)*(n+5)^7

/-- Reuse the already certified degree procedure, with the representation
    bounds supplied by actual canonical D3 frames. -/
theorem degree_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h14 : lookup P 14=some muScanBody) (h20 : lookup P 20=some ternaryBody15)
    (h21 : lookup P 21=some degreeScanBody15) (h100 : lookup P 100=some appendBody)
    (h101 : lookup P 101=some rangeBody) (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (u : Fin n) :
    BoundedRun P [edgesVal G,stateVal s,.nat u.val,.nat n] degreeBody15
      (.nat (degree19 G s u).1) (degreeFactor20 P n) := by
  obtain ⟨t,ev,bt⟩:=degree_source_execution15 P h0 h14 h20 h21 h100 h101 G s hs he u
  refine ⟨t,?_,bt.trans (degreeTime_polynomial15 P n)⟩
  simpa only [degreeUC_value,degree_value19] using ev

theorem degree_counter_eval20 {n : Nat} (P : Program) (h0 : lookup P 0=some memPairBody)
    (h14 : lookup P 14=some muScanBody) (h20 : lookup P 20=some ternaryBody15)
    (h21 : lookup P 21=some degreeScanBody15) (h100 : lookup P 100=some appendBody)
    (h101 : lookup P 101=some rangeBody) (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (u : Fin n) :
    BoundedRun P [edgesVal G,stateVal s,.nat u.val,.nat n] degreeBody15
      (.nat (degree19 G s u).1) (degreeFactor20 P n*(degree19 G s u).2) := by
  obtain ⟨t,ev,bt⟩:=degree_eval20 P h0 h14 h20 h21 h100 h101 G s hs he u
  have positive : 1≤(degree19 G s u).2 := by dsimp only [degree19];omega
  exact ⟨t,ev,bt.trans (by nlinarith)⟩

theorem degree_closed_linked20 {n : Nat} (extra : Program) (G : EGraph n) (s : State n)
    (hs : s.length≤3*n) (he : G.edges.length≤n*n) (u : Fin n) :
    ∃t, Eval (D2Program15.d2Program15++extra)
      [edgesVal G,stateVal s,.nat u.val,.nat n] degreeBody15 (.nat (degree19 G s u).1) t ∧
      t≤(168+extra.length)*degreeFactor20 rulesProgram15 n := by
  obtain ⟨t,ev,bt⟩:=degree_eval20 rulesProgram15 rfl rfl rfl rfl rfl rfl G s hs he u
  have code : Catalog20.PreservesLookup20 rulesProgram15 (D2Program15.d2Program15++extra) := by
    intro label body h
    exact Catalog20.append_preserves_lookup20 _ extra _ _ (Catalog20.rules_lookup_d2_20 _ _ h)
  obtain ⟨v,run,bv⟩:=Catalog20.eval_transport20 code ev
  refine ⟨v,run,?_⟩
  have bound:=bv.trans (Nat.mul_le_mul_left _ bt)
  simpa only [List.length_append,D2Program15.d2_program_length15,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound

end SmallDiameterColoring.D3C65.GeometryRAM20
