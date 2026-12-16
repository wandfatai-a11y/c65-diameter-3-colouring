import SmallDiameterColoring.C65GainGuardedTerminal20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation Physical19 Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Three value words, directly compatible with the operational preferred palette.
The proof field of PaletteWords19 is never evaluated by this expression. -/
def paletteTriple20 (p : PaletteWords19) : Triple20 :=
  (p.words.getD 0 0,p.words.getD 1 0,p.words.getD 2 0)

theorem palette_triple_source20 (p : PaletteWords19) : paletteTriple20 p=tripleOf20 p.spec := by
  unfold paletteTriple20 tripleOf20
  have h0:=p.represents (0:Color)
  have h1:=p.represents (1:Color)
  have h2:=p.represents (2:Color)
  change p.words.getD 0 0=p.spec 0 at h0
  change p.words.getD 1 0=p.spec 1 at h1
  change p.words.getD 2 0=p.spec 2 at h2
  rw [h0,h1,h2]

def paletteBody20 : Expr := .ite (.bin .eq (.var 1) (.var 0))
  (.ite (.bin .eq (.var 2) (.lit 0)) (.fst (.var 3))
    (.ite (.bin .eq (.var 2) (.lit 1)) (.fst (.snd (.var 3))) (.snd (.snd (.var 3)))))
  (.var 2)

def paletteTariff20 (n : Nat) : Nat := 3*(1+(3*(n+4)+1)^3)+100

theorem palette_execution20 {n : Nat} (code : Program) (p : PaletteWords19)
    (y i : Fin n) (a : Color) :
    ∃ticks,Eval code [.nat y.val,.nat i.val,.nat a.val,tripleValue20 (paletteTriple20 p)]
      paletteBody20 (.nat (if i=y then p.spec a else a).val) ticks ∧ ticks≤paletteTariff20 n := by
  let env:=[Value.nat y.val,.nat i.val,.nat a.val,tripleValue20 (paletteTriple20 p)]
  let ceiling:=1+(3*(n+4)+1)^3
  have eqBound : scalarCost .eq i.val y.val≤ceiling := by
    apply Arithmetic.scalarCost_bound .eq _ _ (n+4)
    · have hi:=i.isLt;omega
    · have hy:=y.isLt;omega
    · simp only [evalOp];split <;> omega
  have zeroBound : scalarCost .eq a.val 0≤ceiling := by
    apply Arithmetic.scalarCost_bound .eq _ _ (n+4)
    · have ha:=a.isLt;omega
    · omega
    · simp only [evalOp];split <;> omega
  have oneBound : scalarCost .eq a.val 1≤ceiling := by
    apply Arithmetic.scalarCost_bound .eq _ _ (n+4)
    · have ha:=a.isLt;omega
    · omega
    · simp only [evalOp];split <;> omega
  have tested : Eval code env (.bin .eq (.var 1) (.var 0)) (.nat (evalOp .eq i.val y.val))
      (2+1+scalarCost .eq i.val y.val) := Eval.bin .eq (Eval.var rfl) (Eval.var rfl)
  by_cases same : i=y
  · subst i
    have trueTest : Eval code env (.bin .eq (.var 1) (.var 0)) (.nat 1)
        (2+1+scalarCost .eq y.val y.val) := by simpa only [evalOp,ite_true] using tested
    have selected : ∃t,Eval code env
        (.ite (.bin .eq (.var 2) (.lit 0)) (.fst (.var 3))
          (.ite (.bin .eq (.var 2) (.lit 1)) (.fst (.snd (.var 3))) (.snd (.snd (.var 3)))))
        (.nat (p.spec a).val) t ∧ t≤2*ceiling+50 := by
      have zeroTest : Eval code env (.bin .eq (.var 2) (.lit 0)) (.nat (evalOp .eq a.val 0))
          (3+1+scalarCost .eq a.val 0) := by
        simpa only [Nat.size_zero] using Eval.bin .eq (Eval.var rfl) (Eval.lit env 0)
      have oneTest : Eval code env (.bin .eq (.var 2) (.lit 1)) (.nat (evalOp .eq a.val 1))
          (3+2+scalarCost .eq a.val 1) := by
        simpa only [Nat.size_one] using Eval.bin .eq (Eval.var rfl) (Eval.lit env 1)
      fin_cases a
      · change scalarCost .eq 0 0≤ceiling at zeroBound
        change scalarCost .eq 0 1≤ceiling at oneBound
        refine ⟨(3+1+scalarCost .eq 0 0)+5+1+1,?_,by omega⟩
        have head : Eval code env (.fst (.var 3)) (.nat (p.spec 0).val) 5 := by
          simpa only [env,palette_triple_source20,tripleValue20,tripleOf20,moveVal] using Eval.fst (Eval.var (p:=code) (env:=env) (i:=3) rfl)
        simpa only [evalOp,ite_true,Nat.size_one] using
          Eval.ite_pos (no:=.ite (.bin .eq (.var 2) (.lit 1)) (.fst (.snd (.var 3))) (.snd (.snd (.var 3))))
            (by decide : (1:Nat)≠0) zeroTest head
      · change scalarCost .eq 1 0≤ceiling at zeroBound
        change scalarCost .eq 1 1≤ceiling at oneBound
        have head : Eval code env (.fst (.snd (.var 3))) (.nat (p.spec 1).val) 6 := by
          simpa only [env,palette_triple_source20,tripleValue20,tripleOf20,moveVal] using Eval.fst (Eval.snd (Eval.var (p:=code) (env:=env) (i:=3) rfl))
        have inner:=Eval.ite_pos (no:=.snd (.snd (.var 3))) (by decide : (1:Nat)≠0) oneTest head
        refine ⟨(3+1+scalarCost .eq 1 0)+((3+2+scalarCost .eq 1 1)+6+1+1)+1,?_,by omega⟩
        simpa only [evalOp,ite_true,ite_false,Nat.size_one] using Eval.ite_zero (yes:=.fst (.var 3)) zeroTest inner
      · change scalarCost .eq 2 0≤ceiling at zeroBound
        change scalarCost .eq 2 1≤ceiling at oneBound
        have head : Eval code env (.snd (.snd (.var 3))) (.nat (p.spec 2).val) 6 := by
          simpa only [env,palette_triple_source20,tripleValue20,tripleOf20,moveVal] using Eval.snd (Eval.snd (Eval.var (p:=code) (env:=env) (i:=3) rfl))
        have inner:=Eval.ite_zero (yes:=.fst (.snd (.var 3))) oneTest head
        refine ⟨(3+1+scalarCost .eq 2 0)+((3+2+scalarCost .eq 2 1)+6+1)+1,?_,by omega⟩
        simpa only [evalOp,ite_true,ite_false,Nat.size_one] using Eval.ite_zero (yes:=.fst (.var 3)) zeroTest inner
    obtain ⟨ts,selected,cost⟩:=selected
    refine ⟨(2+1+scalarCost .eq y.val y.val)+ts+1+1,?_,?_⟩
    · simpa only [paletteBody20,ite_true,Nat.size_one] using Eval.ite_pos (no:=.var 2) (by decide : (1:Nat)≠0) trueTest selected
    · unfold paletteTariff20;dsimp only [ceiling] at *;omega
  · have ne : i.val≠y.val := fun h => same (Fin.ext h)
    have falseTest : Eval code env (.bin .eq (.var 1) (.var 0)) (.nat 0)
        (2+1+scalarCost .eq i.val y.val) := by simpa only [evalOp,if_neg ne] using tested
    refine ⟨(2+1+scalarCost .eq i.val y.val)+3+1,?_,?_⟩
    · simpa only [paletteBody20,if_neg same] using
        Eval.ite_zero (yes:=.ite (.bin .eq (.var 2) (.lit 0)) (.fst (.var 3))
          (.ite (.bin .eq (.var 2) (.lit 1)) (.fst (.snd (.var 3))) (.snd (.snd (.var 3))))) falseTest (Eval.var (p:=code) (env:=env) (i:=2) rfl)
    · unfold paletteTariff20;dsimp only [ceiling] at *;omega

end SmallDiameterColoring.D3C65.Gain.Physical20
