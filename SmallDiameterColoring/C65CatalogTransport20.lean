import SmallDiameterColoring.CommonMachine14

namespace SmallDiameterColoring.SIM14.Catalog20
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- All bodies visible in the old catalog remain visible in the linked code. -/
def PreservesLookup20 (p q : Program) : Prop :=
  ∀label body, lookup p label=some body → lookup q label=some body

mutual
theorem eval_transport20 {p q : Program} (code : PreservesLookup20 p q)
    {env : List Value} {e : Expr} {v : Value} {t : Nat} (run : Eval p env e v t) :
    ∃u, Eval q env e v u ∧ u≤(q.length+1)*t := by
  have factor : 1≤q.length+1 := by omega
  cases run with
  | var h => exact ⟨_,.var h,by nlinarith⟩
  | lit env n => exact ⟨_,.lit env n,by nlinarith⟩
  | nil env => exact ⟨_,.nil env,by simp⟩
  | pair ha hb =>
    obtain ⟨a,ea,ba⟩:=eval_transport20 code ha
    obtain ⟨b,eb,bb⟩:=eval_transport20 code hb
    exact ⟨_,.pair ea eb,by nlinarith⟩
  | fst h =>
    obtain ⟨u,hu,bu⟩:=eval_transport20 code h
    exact ⟨_,.fst hu,by nlinarith⟩
  | snd h =>
    obtain ⟨u,hu,bu⟩:=eval_transport20 code h
    exact ⟨_,.snd hu,by nlinarith⟩
  | isnil_nil h =>
    obtain ⟨u,hu,bu⟩:=eval_transport20 code h
    exact ⟨_,.isnil_nil hu,by nlinarith⟩
  | isnil_nat h =>
    obtain ⟨u,hu,bu⟩:=eval_transport20 code h
    exact ⟨_,.isnil_nat hu,by nlinarith⟩
  | isnil_pair h =>
    obtain ⟨u,hu,bu⟩:=eval_transport20 code h
    exact ⟨_,.isnil_pair hu,by nlinarith⟩
  | bin op ha hb =>
    obtain ⟨a,ea,ba⟩:=eval_transport20 code ha
    obtain ⟨b,eb,bb⟩:=eval_transport20 code hb
    exact ⟨_,.bin op ea eb,by nlinarith⟩
  | ite_zero hc hn =>
    obtain ⟨a,ea,ba⟩:=eval_transport20 code hc
    obtain ⟨b,eb,bb⟩:=eval_transport20 code hn
    exact ⟨_,.ite_zero ea eb,by nlinarith⟩
  | ite_pos nz hc hy =>
    obtain ⟨a,ea,ba⟩:=eval_transport20 code hc
    obtain ⟨b,eb,bb⟩:=eval_transport20 code hy
    exact ⟨_,.ite_pos nz ea eb,by nlinarith⟩
  | letE he hb =>
    obtain ⟨a,ea,ba⟩:=eval_transport20 code he
    obtain ⟨b,eb,bb⟩:=eval_transport20 code hb
    exact ⟨_,.letE ea eb,by nlinarith⟩
  | call ha found hb =>
    obtain ⟨a,ea,ba⟩:=evals_transport20 code ha
    obtain ⟨b,eb,bb⟩:=eval_transport20 code hb
    exact ⟨_,.call ea (code _ _ found) eb,by nlinarith⟩
termination_by t
decreasing_by all_goals (try unfold scalarCost); all_goals omega

theorem evals_transport20 {p q : Program} (code : PreservesLookup20 p q)
    {env vs : List Value} {es : List Expr} {t : Nat} (run : Evals p env es vs t) :
    ∃u, Evals q env es vs u ∧ u≤(q.length+1)*t := by
  have factor : 1≤q.length+1 := by omega
  cases run with
  | nil env => exact ⟨_,.nil env,by simp⟩
  | cons he hs =>
    obtain ⟨a,ea,ba⟩:=eval_transport20 code he
    obtain ⟨b,eb,bb⟩:=evals_transport20 code hs
    exact ⟨_,.cons ea eb,by nlinarith⟩
termination_by t
decreasing_by all_goals omega
end

theorem append_preserves_lookup20 (p extra : Program) : PreservesLookup20 p (p++extra) := by
  intro label body found
  unfold lookup at *
  rw [List.find?_append]
  cases h : p.find? (fun entry => entry.1==label) with
  | none => simp [h] at found
  | some entry => simpa [h] using found

theorem eval_append20 {p : Program} (extra : Program) {env : List Value}
    {e : Expr} {v : Value} {t : Nat} (run : Eval p env e v t) :
    ∃u, Eval (p++extra) env e v u ∧ u≤((p++extra).length+1)*t :=
  eval_transport20 (append_preserves_lookup20 p extra) run

end SmallDiameterColoring.SIM14.Catalog20
