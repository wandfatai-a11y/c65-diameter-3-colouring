import SmallDiameterColoring.C65GainLeafSource21
import SmallDiameterColoring.C65SamplingQueries20

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation SIM14.Family15 SIM14.SAT SIM14.Catalog20 SamplingRAM20
open Physical19 Physical20 Phase18
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def gainLeafFindBody21 : Expr := .ite (.isnil (.var 0)) .nil
  (.letE (.call 13006 [.fst (.var 0),.var 1])
    (.ite (.isnil (.var 0)) (.call 13007 [.snd (.var 1),.var 2]) (.var 0)))

def gainLeafContextExpr21 : Expr := .pair (.var 2) (.pair (.var 3) (.pair (.var 4) (.var 1)))

def gainLeafBody21 : Expr := .letE (.call 13009 [.var 1,.var 0])
  (.letE (.call 251 [.var 0]) (.letE gainLeafContextExpr21 (.call 13007 [.var 1,.var 0])))

def gainLeafEntries21 : Program :=
  [(251,coloringsBody),(252,expandBody),(253,expandAllBody),
   (9400,Ordinary19.ternaryBody19),(9401,ternaryAdapter20),(9402,ternaryScan20),
   (13007,gainLeafFindBody21),(13008,gainLeafBody21),(13009,ternariesBody20)]

def gainLeafProgram21 : Program := gainLeafTrialProgram21++gainLeafEntries21

def gainLeafFindCoefficient21 : Nat :=
  (gainLeafProgram21.length+1)*gainLeafTrialCoefficient21+2*gainLeafProgram21.length+100

def gainLeafFindStep21 (n : Nat) : Nat := gainLeafFindCoefficient21*(n+10)^26

theorem gain_leaf_find_execution21 {n : Nat} (s : Flat19 n) (seeds : List (Fin n))
    (hl:s.domains.length≤3*n) (ht:s.tables.length≤9*n*n)
    (bound:∀z∈s.tables,z.1≤3*n+3 ∧ z.2≤3*n+3) (hv:seeds.length≤n)
    (guesses : List (Sampling.ColoringData n)) (hg:∀a∈guesses,a.GuessOnly ∧ a.depth≤n) :
    BoundedRun gainLeafProgram21 [guessesVal guesses,gainLeafContext21 s seeds] gainLeafFindBody21
      (gainColorsOption21 (guesses.findSome? (gainLeafTrial21 s seeds)))
      ((guesses.length+1)*gainLeafFindStep21 n) := by
  let P:=gainLeafProgram21
  let ctx:=gainLeafContext21 s seeds
  let K:=gainLeafFindStep21 n
  have one:1≤(n+10)^26:=Nat.one_le_pow _ _ (by omega)
  have fixed:2*P.length+100≤K := by
    calc
      2*P.length+100≤gainLeafFindCoefficient21 := by unfold gainLeafFindCoefficient21;dsimp only [P];omega
      _≤gainLeafFindCoefficient21*(n+10)^26 := Nat.le_mul_of_pos_right _ (by omega)
  induction guesses with
  | nil =>
    have test:Eval P [guessesVal (n:=n) [],ctx] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    refine ⟨5,?_,?_⟩
    · simpa only [gainLeafFindBody21,guessesVal,List.map_nil,listVal,List.findSome?_nil,
        gainColorsOption21,Nat.size_one] using
          Eval.ite_pos (no:=.letE (.call 13006 [.fst (.var 0),.var 1])
            (.ite (.isnil (.var 0)) (.call 13007 [.snd (.var 1),.var 2]) (.var 0))) (by decide:(1:Nat)≠0) test (Eval.nil _)
    · simp only [List.length_nil,Nat.zero_add,Nat.one_mul];omega
  | cons a guesses ih =>
    obtain ⟨guess,depth⟩:=hg a (by simp)
    obtain ⟨t,trial,trialCost⟩:=gain_leaf_trial_execution21 s seeds a guess hl ht bound
    obtain ⟨tp,trialRun,transport⟩:=eval_append20 gainLeafEntries21 trial
    have paid:tp≤(P.length+1)*(gainLeafTrialCoefficient21*(n+10)^26) :=
      (transport.trans (Nat.mul_le_mul_left _ trialCost)).trans
        (Nat.mul_le_mul_left _ (gain_leaf_trial_polynomial21 s seeds a hl hv depth))
    have direct:tp+2*P.length+100≤K := by
      have extra:=Nat.le_mul_of_pos_right (2*P.length+100) (by omega:0<(n+10)^26)
      calc
        tp+2*P.length+100=tp+(2*P.length+100) := by omega
        _≤(P.length+1)*(gainLeafTrialCoefficient21*(n+10)^26)+(2*P.length+100)*(n+10)^26 := Nat.add_le_add paid extra
        _=K := by dsimp only [K,gainLeafFindStep21,gainLeafFindCoefficient21,P];ring
    have args:Evals P [guessesVal (a::guesses),ctx] [.fst (.var 0),.var 1] [guessVal a,ctx] 7 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have called:=Eval.call args (show lookup P 13006=some gainLeafTrialBody21 from rfl) trialRun
    have test:Eval P [guessesVal (a::guesses),ctx] (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    cases found:gainLeafTrial21 s seeds a with
    | some colors =>
      rw [found] at called
      let env:=[gainColorsOption21 (some colors),guessesVal (a::guesses),ctx]
      have innerTest:Eval P env (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
      have finish:=Eval.ite_zero (yes:=.call 13007 [.snd (.var 1),.var 2]) innerTest
        (Eval.var (p:=P) (env:=env) (i:=0) rfl)
      have run:=Eval.ite_zero (yes:=.nil) test (Eval.letE called finish)
      refine ⟨tp+P.length+16,?_,?_⟩
      · convert run using 1 <;>
          (try simp only [gainLeafFindBody21,List.findSome?_cons,found,gainColorsOption21,ctx,env,Nat.size_one]) <;> ring
      · try simp only [List.length_cons]
        nlinarith
    | none =>
      obtain ⟨tr,tail,tailCost⟩:=ih (by intro b hb;exact hg b (by simp [hb]))
      rw [found] at called
      let env:=[Value.nil,guessesVal (a::guesses),ctx]
      have recArgs:Evals P env [.snd (.var 1),.var 2] [guessesVal guesses,ctx] 9 :=
        Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
      have recCall:=Eval.call recArgs (show lookup P 13007=some gainLeafFindBody21 from rfl) tail
      have innerTest:Eval P env (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
      have finish:=Eval.ite_pos (no:=.var 0) (by decide:(1:Nat)≠0) innerTest recCall
      have run:=Eval.ite_zero (yes:=.nil) test (Eval.letE called finish)
      refine ⟨tp+tr+2*P.length+26,?_,?_⟩
      · convert run using 1 <;>
          (try simp only [gainLeafFindBody21,List.findSome?_cons,found,gainColorsOption21,ctx,env,Nat.size_one]) <;> ring
      · try simp only [List.length_cons]
        nlinarith

end SmallDiameterColoring.D3C65.Gain.Control21
