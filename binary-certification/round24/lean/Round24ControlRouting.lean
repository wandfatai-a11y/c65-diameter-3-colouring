import Round23MemoryHistorical_BinaryAllocateTM216

namespace SmallDiameterColoring.SIM24.Control

abbrev Banks := fun _ : Fin 5 => Bool
abbrev Reg := Option Bool
abbrev Stmt (L : Type) := Turing.TM2.Stmt Banks L Reg
abbrev Cfg (L : Type) := Turing.TM2.Cfg Banks L Reg

/-- An existing fragment keeps the same data operations. Its halt instruction
    transfers control to the caller without an extra stack operation. -/
def routeStmt {L R : Type} (label : L → R) (ret : R) : Stmt L → Stmt R
  | .push k f q => .push k f (routeStmt label ret q)
  | .peek k f q => .peek k f (routeStmt label ret q)
  | .pop k f q => .pop k f (routeStmt label ret q)
  | .load f q => .load f (routeStmt label ret q)
  | .branch f a b => .branch f (routeStmt label ret a) (routeStmt label ret b)
  | .goto f => .goto (label ∘ f)
  | .halt => .goto (fun _ => ret)

def instructionDepth {L : Type} : Stmt L → Nat
  | .push _ _ next | .peek _ _ next | .pop _ _ next | .load _ next => 1+instructionDepth next
  | .branch _ yes no => 1+max (instructionDepth yes) (instructionDepth no)
  | .goto _ | .halt => 1

theorem route_depth {L R : Type} (label : L → R) (ret : R) (s : Stmt L) :
    instructionDepth (routeStmt label ret s) = instructionDepth s := by
  induction s <;> simp_all [routeStmt,instructionDepth]

def routeCfg {L R : Type} (label : L → R) (ret : R) (c : Cfg L) : Cfg R :=
  ⟨some (c.l.elim ret label),c.var,c.stk⟩

theorem route_stepAux {L R : Type} (label : L → R) (ret : R)
    (s : Stmt L) (v : Reg) (banks : Fin 5 → List Bool) :
    Turing.TM2.stepAux (routeStmt label ret s) v banks =
      routeCfg label ret (Turing.TM2.stepAux s v banks) := by
  induction s generalizing v banks with
  | branch f _ _ hi hj =>
    simp only [routeStmt, Turing.TM2.stepAux]
    cases f v <;> simp_all
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih =>
    simp only [routeStmt, Turing.TM2.stepAux]
    apply ih
  | goto _ | halt => rfl

theorem route_step {L R : Type} (label : L → R) (ret : R)
    (src : L → Stmt L) (dst : R → Stmt R)
    (table : ∀ l, dst (label l) = routeStmt label ret (src l))
    (c d : Cfg L) (next : Turing.TM2.step src c = some d) :
    Turing.TM2.step dst (routeCfg label ret c) = some (routeCfg label ret d) := by
  rcases c with ⟨l,v,banks⟩
  cases l with
  | none => contradiction
  | some l =>
    have hd := Option.some.inj next
    subst d
    simp only [routeCfg, Option.elim, Turing.TM2.step, table, route_stepAux]

theorem bind_iter_none {S : Type} (step : S → Option S) (n : Nat) :
    (flip bind step)^[n] (none : Option S) = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem route_iter {L R : Type} (label : L → R) (ret : R)
    (src : L → Stmt L) (dst : R → Stmt R)
    (table : ∀ l, dst (label l) = routeStmt label ret (src l))
    (n : Nat) (a b : Cfg L)
    (trace : (flip bind (Turing.TM2.step src))^[n] (some a) = some b) :
    (flip bind (Turing.TM2.step dst))^[n] (some (routeCfg label ret a)) =
      some (routeCfg label ret b) := by
  induction n generalizing a with
  | zero =>
    have eq : a=b := Option.some.inj trace
    subst b
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at trace ⊢
    change (flip bind (Turing.TM2.step src))^[n] (Turing.TM2.step src a) = some b at trace
    change (flip bind (Turing.TM2.step dst))^[n]
      (Turing.TM2.step dst (routeCfg label ret a)) = some (routeCfg label ret b)
    cases hs : Turing.TM2.step src a with
    | none => rw [hs, bind_iter_none] at trace; contradiction
    | some middle =>
      rw [route_step label ret src dst table _ _ hs]
      exact ih middle (by simpa only [hs] using trace)

def route_run {L R : Type} (label : L → R) (ret : R)
    (src : L → Stmt L) (dst : R → Stmt R)
    (table : ∀ l, dst (label l) = routeStmt label ret (src l))
    {a b : Cfg L} {time : Nat}
    (run : Turing.EvalsToInTime (Turing.TM2.step src) a (some b) time) :
    Turing.EvalsToInTime (Turing.TM2.step dst) (routeCfg label ret a)
      (some (routeCfg label ret b)) time :=
  ⟨⟨run.steps, route_iter label ret src dst table _ _ _ run.evals_in_steps⟩, run.steps_le_m⟩

theorem halt_label {L : Type} {p : L → Stmt L} {c : Cfg L}
    (stopped : Turing.TM2.step p c = none) : c.l = none := by
  cases c with
  | mk l v banks => cases l <;> simp_all [Turing.TM2.step]

#print axioms route_run
end SmallDiameterColoring.SIM24.Control
