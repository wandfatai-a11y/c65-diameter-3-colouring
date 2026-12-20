import Round24ControlRouting

namespace SmallDiameterColoring.SIM24.Control

abbrev PortStmt (k : Nat) (L : Type) := Turing.TM2.Stmt (fun _ : Fin k => Bool) L Reg
abbrev PortCfg (k : Nat) (L : Type) := Turing.TM2.Cfg (fun _ : Fin k => Bool) L Reg

def portStmt {k n : Nat} {L R : Type} (port : Fin k ↪ Fin n)
    (label : L → R) (ret : R) : PortStmt k L → PortStmt n R
  | .push i f q => .push (port i) f (portStmt port label ret q)
  | .peek i f q => .peek (port i) f (portStmt port label ret q)
  | .pop i f q => .pop (port i) f (portStmt port label ret q)
  | .load f q => .load f (portStmt port label ret q)
  | .branch f a b => .branch f (portStmt port label ret a) (portStmt port label ret b)
  | .goto f => .goto (label ∘ f)
  | .halt => .goto (fun _ => ret)

def ports {k n : Nat} (port : Fin k ↪ Fin n) (banks : Fin n → List Bool) : Fin k → List Bool :=
  banks ∘ port

private theorem ports_update {k n : Nat} (port : Fin k ↪ Fin n) (banks : Fin n → List Bool)
    (i : Fin k) (w : List Bool) :
    ports port (Function.update banks (port i) w) = Function.update (ports port banks) i w := by
  funext j
  by_cases eq : j=i
  · subst j; simp [ports]
  · have diff : port j ≠ port i := fun h => eq (port.injective h)
    simp [ports,eq,diff]

def PortsRel {k n : Nat} {L R : Type} (port : Fin k ↪ Fin n) (label : L → R)
    (ret : R) (a : PortCfg k L) (b : PortCfg n R) : Prop :=
  b.l = some (a.l.elim ret label) ∧ b.var = a.var ∧ ports port b.stk = a.stk

def ScratchStable {k n : Nat} {R : Type} (port : Fin k ↪ Fin n) (b c : PortCfg n R) : Prop :=
  ∀ j, (∀ i, port i ≠ j) → c.stk j = b.stk j

theorem port_aux {k n : Nat} {L R : Type} (port : Fin k ↪ Fin n) (label : L → R) (ret : R)
    (q : PortStmt k L) (v : Reg) (banks : Fin n → List Bool) :
    let before := (⟨none,v,banks⟩ : PortCfg n R)
    let after := Turing.TM2.stepAux (portStmt port label ret q) v banks
    PortsRel port label ret (Turing.TM2.stepAux q v (ports port banks)) after ∧
      ScratchStable port before after := by
  induction q generalizing banks v with
  | push i f q ih =>
    have h := ih v (Function.update banks (port i) (f v :: banks (port i)))
    rw [ports_update] at h
    refine ⟨h.1,?_⟩
    intro j hj
    simp only [portStmt,Turing.TM2.stepAux]
    exact (h.2 j hj).trans (Function.update_of_ne (hj i).symm _ _)
  | pop i f q ih =>
    have h := ih (f v (banks (port i)).head?) (Function.update banks (port i) (banks (port i)).tail)
    rw [ports_update] at h
    refine ⟨h.1,?_⟩
    intro j hj
    simp only [portStmt,Turing.TM2.stepAux]
    exact (h.2 j hj).trans (Function.update_of_ne (hj i).symm _ _)
  | peek i f q ih => exact ih (f v (banks (port i)).head?) banks
  | load f q ih => exact ih (f v) banks
  | branch f yes no ih1 ih2 =>
    cases h : f v with
    | false => simpa [portStmt,Turing.TM2.stepAux,h] using ih2 v banks
    | true => simpa [portStmt,Turing.TM2.stepAux,h] using ih1 v banks
  | goto _ | halt => exact ⟨⟨rfl,rfl,rfl⟩,fun _ _ => rfl⟩

theorem port_step {k n : Nat} {L R : Type} (port : Fin k ↪ Fin n) (label : L → R) (ret : R)
    (p : L → PortStmt k L) (m : R → PortStmt n R)
    (table : ∀ l, m (label l) = portStmt port label ret (p l))
    {a z : PortCfg k L} {b : PortCfg n R}
    (rep : PortsRel port label ret a b) (hs : Turing.TM2.step p a = some z) :
    ∃ c, Turing.TM2.step m b = some c ∧ PortsRel port label ret z c ∧ ScratchStable port b c := by
  rcases a with ⟨l,v,s⟩
  rcases b with ⟨l',v',s'⟩
  cases l with
  | none => contradiction
  | some l =>
    rcases rep with ⟨he,hv,ht⟩
    change l'=some (label l) at he
    change v'=v at hv
    change ports port s'=s at ht
    subst l'
    subst v'
    subst s
    have hz := Option.some.inj hs
    subst z
    exact ⟨_,by simp [Turing.TM2.step,table],(port_aux port label ret (p l) v s').1,
      (port_aux port label ret (p l) v s').2⟩

theorem port_iter {k n : Nat} {L R : Type} (port : Fin k ↪ Fin n) (label : L → R) (ret : R)
    (p : L → PortStmt k L) (m : R → PortStmt n R)
    (table : ∀ l, m (label l) = portStmt port label ret (p l)) (t : Nat)
    {a z : PortCfg k L} {b : PortCfg n R}
    (rep : PortsRel port label ret a b) (run : (flip bind (Turing.TM2.step p))^[t] (some a) = some z) :
    ∃ c, (flip bind (Turing.TM2.step m))^[t] (some b) = some c ∧
      PortsRel port label ret z c ∧ ScratchStable port b c := by
  induction t generalizing a b with
  | zero =>
    have h : a=z := Option.some.inj run
    subst z
    exact ⟨b,rfl,rep,fun _ _ => rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply] at run
    change (flip bind (Turing.TM2.step p))^[t] (Turing.TM2.step p a) = some z at run
    cases hs : Turing.TM2.step p a with
    | none => rw [hs,bind_iter_none] at run; contradiction
    | some a' =>
      obtain ⟨b',hb',rep',keep⟩ := port_step port label ret p m table rep hs
      obtain ⟨c,hc,repC,keepC⟩ := ih rep' (by simpa only [hs] using run)
      refine ⟨c,?_,repC,fun j hj => (keepC j hj).trans (keep j hj)⟩
      rw [Function.iterate_succ_apply]
      change (flip bind (Turing.TM2.step m))^[t] (Turing.TM2.step m b) = some c
      rw [hb']; exact hc

theorem port_run {k n : Nat} {L R : Type} (port : Fin k ↪ Fin n) (label : L → R) (ret : R)
    (p : L → PortStmt k L) (m : R → PortStmt n R)
    (table : ∀ l, m (label l) = portStmt port label ret (p l))
    {a z : PortCfg k L} {b : PortCfg n R} {t : Nat}
    (rep : PortsRel port label ret a b)
    (run : Turing.EvalsToInTime (Turing.TM2.step p) a (some z) t) :
    ∃ c, Nonempty (Turing.EvalsToInTime (Turing.TM2.step m) b (some c) t) ∧
      PortsRel port label ret z c ∧ ScratchStable port b c := by
  obtain ⟨c,hc,hrep,keep⟩ := port_iter port label ret p m table run.steps rep run.evals_in_steps
  exact ⟨c,⟨⟨⟨run.steps,hc⟩,run.steps_le_m⟩⟩,hrep,keep⟩

#print axioms port_run
end SmallDiameterColoring.SIM24.Control
