import SmallDiameterColoring.C65GainChildRAM20
import SmallDiameterColoring.PinProgram15

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation SIM14.Family15 SIM14.Catalog20 Physical19 Physical20 Phase18
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def samplePinFlat21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n)) (a : Sampling.ColoringData n) : Flat19 n :=
  {s with domains:=Exec.pin s.domains seeds (TwoSAT.eraseColoring a.query)}

theorem sample_pin_source21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n)) (a : Sampling.ColoringData n) :
    decode19 (samplePinFlat21 s seeds a)=samplePin (decode19 s) seeds (TwoSAT.eraseColoring a.query) := by
  apply Storage18.instance_fields_ext18
  · funext u
    ext c
    simp only [samplePinFlat21,decode19,samplePin,restrict,Finset.mem_filter,Finset.mem_univ,true_and,
      Exec.pin,sem,List.mem_filter,decide_eq_true_eq]
    tauto
  · rfl

def sampleChildFlat21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n)) (a : Sampling.ColoringData n) : Flat19 n :=
  (closeC19 (samplePinFlat21 s seeds a)).1

theorem sample_child_source21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n)) (a : Sampling.ColoringData n) :
    decode19 (sampleChildFlat21 s seeds a)=sampleChild (decode19 s) seeds (TwoSAT.eraseColoring a.query) := by
  rw [sampleChildFlat21,close_result19,sample_pin_source21]
  rfl

theorem sample_pin_shape21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n)) (a : Sampling.ColoringData n) :
    (samplePinFlat21 s seeds a).domains.Sublist s.domains ∧ (samplePinFlat21 s seeds a).tables=s.tables :=
  ⟨List.filter_sublist,rfl⟩

theorem sample_child_shape21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n)) (a : Sampling.ColoringData n) :
    (sampleChildFlat21 s seeds a).domains.Sublist s.domains ∧ (sampleChildFlat21 s seeds a).tables=s.tables := by
  have pin:=sample_pin_shape21 s seeds a
  exact ⟨(close_domains_sublist20 _).trans pin.1,(close_tables19 _).trans pin.2⟩

-- [n,domains,tables,seeds,finite const/update guess]
def sampleGainBody21 : Expr := .letE (.call 255 [.var 1,.var 3,.var 4])
  (.letE (.call 9008 [.var 1,.var 3,.var 0]) (.pair (.var 0) (.var 4)))

def sampleGainEntries21 : Program := [(16,assignedBody),(250,queryBody),(255,pinBody),(13005,sampleGainBody21)]
def sampleGainProgram21 : Program := gainFinalProgram20++sampleGainEntries21

theorem sample_gain_preserves_closure21 : PreservesLookup20 completeClosureProgram19 sampleGainProgram21 := by
  intro label body found
  exact append_preserves_lookup20 gainFinalProgram20 sampleGainEntries21 label body
    (append_preserves_lookup20 gainTerminalProgram20 gainFinalExtra20 label body
      (terminal_catalog_preserves_generator20 label body found))

theorem sample_gain_preserves_terminal21 : PreservesLookup20 gainFinalProgram20 sampleGainProgram21 :=
  append_preserves_lookup20 _ _

def sampleGainFee21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n)) (a : Sampling.ColoringData n) : Nat :=
  (seeds.length+1)*pinUnit sampleGainProgram21 n a.depth s.domains.length+
    (sampleGainProgram21.length+1)*1000000000000*(n+3)^8+2*sampleGainProgram21.length+100

theorem sample_gain_execution21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n))
    (a : Sampling.ColoringData n) (guess:a.GuessOnly)
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) :
    BoundedRun sampleGainProgram21
      [.nat n,stateVal s.domains,pairsVal s.tables,listVal (seeds.map fun v=>.nat v.val),guessVal a]
      sampleGainBody21 (flatValue20 (sampleChildFlat21 s seeds a)) (sampleGainFee21 s seeds a) := by
  let P:=sampleGainProgram21
  let pinned:=samplePinFlat21 s seeds a
  let env0:=[Value.nat n,stateVal s.domains,pairsVal s.tables,listVal (seeds.map fun v=>.nat v.val),guessVal a]
  let env1:=stateVal pinned.domains::env0
  let env2:=stateVal (closeC19 pinned).1.domains::env1
  obtain ⟨tp,ep,bp⟩:=pin_body_execution P rfl rfl rfl s.domains seeds a guess
  have pinArgs:Evals P env0 [.var 1,.var 3,.var 4]
      [stateVal s.domains,listVal (seeds.map fun v=>.nat v.val),guessVal a] 15 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have pinCall:=Eval.call pinArgs (show lookup P 255=some pinBody from rfl) ep
  have shape:=sample_pin_shape21 s seeds a
  obtain ⟨tc,closed,bc⟩:=complete_closure_RAM19 pinned
    (by simpa only [pinned,shape.2] using bound) (shape.1.length_le.trans hl) (by simpa only [pinned,shape.2] using ht)
  obtain ⟨tu,lifted,bu⟩:=eval_transport20 sample_gain_preserves_closure21 closed
  have closeArgs:Evals P env1 [.var 1,.var 3,.var 0] [.nat n,pairsVal pinned.tables,stateVal pinned.domains] 11 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have closeCall:=Eval.call closeArgs (show lookup P 9008=some completeCloseBody19 from rfl) lifted
  have returned:Eval P env2 (.pair (.var 0) (.var 4)) (flatValue20 (sampleChildFlat21 s seeds a)) 7 := by
    change Eval P env2 (.pair (.var 0) (.var 4))
      (.pair (stateVal (closeC19 pinned).1.domains) (pairsVal (closeC19 pinned).1.tables)) 7
    rw [close_tables19]
    exact Eval.pair (Eval.var rfl) (Eval.var rfl)
  have paid:=bu.trans (Nat.mul_le_mul_left (P.length+1) bc)
  rw [←Nat.mul_assoc] at paid
  refine ⟨(15+tp+P.length+1)+((11+tu+P.length+1)+7+1)+1,Eval.letE pinCall (Eval.letE closeCall returned),?_⟩
  unfold sampleGainFee21
  dsimp only [P] at *
  omega

theorem sample_gain_polynomial21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n))
    (a : Sampling.ColoringData n) (hl:s.domains.length≤3*n) (hv:seeds.length≤n) (hd:a.depth≤n) :
    sampleGainFee21 s seeds a≤10^25*(sampleGainProgram21.length+1)*(n+10)^10 := by
  have upper:(seeds.length+1)*pinUnit sampleGainProgram21 n a.depth s.domains.length≤
      (n+1)*pinUnit sampleGainProgram21 n n (3*n) := by
    unfold pinUnit queryFactor assignedFactor Arithmetic.scalarCeiling eqBudget
    gcongr
  unfold sampleGainFee21
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right upper _) _) _).trans
  unfold pinUnit queryFactor assignedFactor Arithmetic.scalarCeiling eqBudget
  generalize sampleGainProgram21.length=K
  ring_nf
  omega

end SmallDiameterColoring.D3C65.Gain.Control21
