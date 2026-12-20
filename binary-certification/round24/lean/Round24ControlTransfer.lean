import Round24ControlRouting

namespace SmallDiameterColoring.SIM24.Control

def move {L : Type} (i j : Fin 5) (loop next : L) : Stmt L :=
  .pop i (fun _ v => v) (.branch Option.isNone (.goto (fun _ => next))
    (.push j (fun v => v.getD false) (.goto (fun _ => loop))))

def keepTwo (i j : Fin 5) (base : Fin 5 → List Bool) (x y : List Bool) :
    Fin 5 → List Bool := Function.update (Function.update base i x) j y

private theorem keepTwo_source {i j : Fin 5} (different : i ≠ j) (base : Fin 5 → List Bool)
    (x y : List Bool) : keepTwo i j base x y i = x := by
  simp [keepTwo, different]

private theorem keepTwo_target (i j : Fin 5) (base : Fin 5 → List Bool)
    (x y : List Bool) : keepTwo i j base x y j = y := by simp [keepTwo]

private theorem keepTwo_left {i j : Fin 5} (different : i ≠ j) (base : Fin 5 → List Bool)
    (x y x' : List Bool) :
    Function.update (keepTwo i j base x y) i x' = keepTwo i j base x' y := by
  funext k
  by_cases hi : k=i
  · subst k; rw [Function.update_self,keepTwo_source different]
  by_cases hj : k=j
  · subst k; rw [Function.update_of_ne different.symm,keepTwo_target,keepTwo_target]
  simp [keepTwo,hi,hj]

private theorem keepTwo_right (i j : Fin 5) (base : Fin 5 → List Bool) (x y y' : List Bool) :
    Function.update (keepTwo i j base x y) j y' = keepTwo i j base x y' := by
  simp [keepTwo,Function.update_idem]

def one {L : Type} {p : L → Stmt L} {a b : Cfg L}
    (next : Turing.TM2.step p a = some b) :
    Turing.EvalsToInTime (Turing.TM2.step p) a (some b) 1 :=
  ⟨⟨1,next⟩,le_rfl⟩

/-- The loop consumes its source and prepends its reverse to the target.
    All other stacks are preserved, and the empty source reaches the next
    controller label with the register reset to `none`. -/
def move_run {L : Type} (p : L → Stmt L) (i j : Fin 5) (different : i ≠ j)
    (loop next : L) (code : p loop = move i j loop next)
    (base : Fin 5 → List Bool) (x y : List Bool) (r : Reg) :
    Turing.EvalsToInTime (Turing.TM2.step p)
      ⟨some loop,r,keepTwo i j base x y⟩
      (some ⟨some next,none,keepTwo i j base [] (x.reverse++y)⟩) (x.length+1) := by
  induction x generalizing y r with
  | nil =>
    apply one
    simp only [Turing.TM2.step,code,move,Turing.TM2.stepAux,keepTwo_source different,
      keepTwo_left different,List.head?,List.tail,Option.isNone,cond_true,List.reverse_nil,List.nil_append]
  | cons a x ih =>
    have first : Turing.EvalsToInTime (Turing.TM2.step p)
        ⟨some loop,r,keepTwo i j base (a::x) y⟩
        (some ⟨some loop,some a,keepTwo i j base x (a::y)⟩) 1 := by
      apply one
      simp only [Turing.TM2.step,code,move,Turing.TM2.stepAux,keepTwo_source different,
        keepTwo_left different,keepTwo_right,keepTwo_target,List.head?,List.tail,Option.isNone,
        cond_false,Option.getD]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_assoc]
      using Turing.EvalsToInTime.trans (Turing.TM2.step p) 1 (x.length+1) _ _ _ first
        (ih (a::y) (some a))

theorem keepTwo_wordBanks {i j : Fin 5} (different : i ≠ j)
    (a b c d e x y : List Bool) :
    keepTwo i j (SIM16.BinaryIndexStack.wordBanks a b c d e) x y =
      fun k => if k=j then y else if k=i then x else SIM16.BinaryIndexStack.wordBanks a b c d e k := by
  funext k
  by_cases hj : k=j
  · subst k; simp [keepTwo]
  by_cases hi : k=i
  · subst k; simp [keepTwo,different]
  simp [keepTwo,hi,hj]

#print axioms move_run
end SmallDiameterColoring.SIM24.Control
