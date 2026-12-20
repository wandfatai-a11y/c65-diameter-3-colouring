import SmallDiameterColoring.BinaryInput16
import SmallDiameterColoring.BinaryWords16
import SmallDiameterColoring.HeapMachineTheorem14
import SmallDiameterColoring.InputHeap15
import SmallDiameterColoring.InputInitialization15

/- Round 16 binary infrastructure, replayed in the public namespace. Each
   section contains the complete body of the indicated archival module. -/

-- Archival module: BinaryGates16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14

def bitExpr (b : Bool) : Expr := .lit (if b then 1 else 0)
def chooseExpr (condition : Expr) (branches : Bool → Expr) : Expr :=
  .ite condition (branches true) (branches false)

theorem choose_execution {p : Program} {env : List Value} {condition : Expr}
    (branches : Bool → Expr) {b : Bool} {v : Value} {tc t : Nat}
    (hc : Eval p env condition (boolVal b) tc) (he : Eval p env (branches b) v t) :
    Eval p env (chooseExpr condition branches) v (tc+t+if b then 2 else 1) := by
  apply ite_bool_execution hc
  cases b <;> exact he

theorem bit_execution (p : Program) (env : List Value) (b : Bool) :
    ∃ t, Eval p env (bitExpr b) (boolVal b) t ∧ t ≤ 2 := by
  refine ⟨_,Eval.lit env (if b then 1 else 0),?_⟩
  cases b <;> simp [Nat.size_zero,Nat.size_one]

-- This is an AST constructor for a finite Boolean table, not an instruction
-- that evaluates a function on runtime words. The emitted body has eight leaves.
def table3Expr (f : Bool → Bool → Bool → Bool) (x y z : Expr) : Expr :=
  chooseExpr x (fun a => chooseExpr y (fun b => chooseExpr z (fun c => bitExpr (f a b c))))

theorem table3_execution (p : Program) (env : List Value) (f : Bool → Bool → Bool → Bool)
    (x y z : Expr) (a b c : Bool) (tx ty tz : Nat)
    (hx : Eval p env x (boolVal a) tx) (hy : Eval p env y (boolVal b) ty)
    (hz : Eval p env z (boolVal c) tz) :
    ∃ t, Eval p env (table3Expr f x y z) (boolVal (f a b c)) t ∧ t ≤ tx+ty+tz+8 := by
  obtain ⟨tl,el,bl⟩ := bit_execution p env (f a b c)
  have ez := choose_execution (fun v => bitExpr (f a b v)) hz el
  have ey := choose_execution (fun v => chooseExpr z (fun w => bitExpr (f a v w))) hy ez
  have ex := choose_execution (fun v => chooseExpr y (fun w => chooseExpr z (fun u => bitExpr (f v w u)))) hx ey
  refine ⟨_,ex,?_⟩
  split <;> split <;> split <;> omega

def sumBit (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c
def carryBit (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem full_adder_value (a b c : Bool) :
    bitValue (sumBit a b c)+2*bitValue (carryBit a b c)=bitValue a+bitValue b+bitValue c := by
  cases a <;> cases b <;> cases c <;> decide

def wordsBody (base step : Expr) : Expr :=
  .ite (.isnil (.var 0)) (.ite (.isnil (.var 1)) base step) step

theorem words_nonempty_execution (p : Program) (a b : List Bool) (extra : List Value)
    (base step : Expr) (v : Value) (t : Nat)
    (e : Eval p (wordVal a::wordVal b::extra) step v t) (h : a≠[] ∨ b≠[]) :
    ∃ u, Eval p (wordVal a::wordVal b::extra) (wordsBody base step) v u ∧ u ≤ t+10 := by
  cases a with
  | nil =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have test0 : Eval p (wordVal []::wordVal (y::ys)::extra) (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
      have test1 : Eval p (wordVal []::wordVal (y::ys)::extra) (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
      have inner := Eval.ite_zero (yes := base) test1 e
      exact ⟨_,Eval.ite_pos (by decide : (1 : Nat)≠0) test0 inner,by simp only [Nat.size_one]; omega⟩
  | cons x xs =>
    have test : Eval p (wordVal (x::xs)::wordVal b::extra) (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    exact ⟨_,Eval.ite_zero test e,by omega⟩

theorem words_empty_execution (p : Program) (extra : List Value)
    (base step : Expr) (v : Value) (t : Nat) (e : Eval p (wordVal []::wordVal []::extra) base v t) :
    ∃ u, Eval p (wordVal []::wordVal []::extra) (wordsBody base step) v u ∧ u ≤ t+10 := by
  have test0 : Eval p (wordVal []::wordVal []::extra) (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
  have test1 : Eval p (wordVal []::wordVal []::extra) (.isnil (.var 1)) (.nat 1) 3 := Eval.isnil_nil (Eval.var rfl)
  have inner := Eval.ite_pos (no := step) (by decide : (1 : Nat)≠0) test1 e
  exact ⟨_,Eval.ite_pos (no := step) (by decide : (1 : Nat)≠0) test0 inner,by simp only [Nat.size_one]; omega⟩

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryArithmetic16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14

theorem bitValue_false : bitValue false=0 := rfl
theorem bitValue_true : bitValue true=1 := rfl

def addCarry : List Bool → List Bool → Bool → List Bool
  | [],[],c => if c then [true] else []
  | x::xs,[],c => sumBit x false c::addCarry xs [] (carryBit x false c)
  | [],y::ys,c => sumBit false y c::addCarry [] ys (carryBit false y c)
  | x::xs,y::ys,c => sumBit x y c::addCarry xs ys (carryBit x y c)

def addBits (a b : List Bool) : List Bool := addCarry a b false

theorem addCarry_value (a b : List Bool) (c : Bool) :
    decode (addCarry a b c)=decode a+decode b+bitValue c := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil => cases c <;> simp [addCarry,decode_cons,decode_nil,bitValue]
    | cons y ys ih =>
      have hi := ih (carryBit false y c)
      have hb := full_adder_value false y c
      simp only [addCarry,decode_cons,decode_nil,bitValue_false] at *
      omega
  | cons x xs ih =>
    cases b with
    | nil =>
      have hi := ih [] (carryBit x false c)
      have hb := full_adder_value x false c
      simp only [addCarry,decode_cons,decode_nil,bitValue_false] at *
      omega
    | cons y ys =>
      have hi := ih ys (carryBit x y c)
      have hb := full_adder_value x y c
      simp only [addCarry,decode_cons] at *
      omega

theorem addBits_value (a b : List Bool) : decode (addBits a b)=decode a+decode b := by
  simpa only [addBits,bitValue,Bool.false_eq_true,ite_false,Nat.add_zero] using addCarry_value a b false

theorem addCarry_length (a b : List Bool) (c : Bool) :
    (addCarry a b c).length ≤ max a.length b.length+1 := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil => cases c <;> simp [addCarry]
    | cons y ys ih => have hi := ih (carryBit false y c); simp only [addCarry,List.length_cons,List.length_nil] at *; omega
  | cons x xs ih =>
    cases b with
    | nil => have hi := ih [] (carryBit x false c); simp only [addCarry,List.length_cons,List.length_nil] at *; omega
    | cons y ys => have hi := ih ys (carryBit x y c); simp only [addCarry,List.length_cons] at *; omega

def borrowBit (a b c : Bool) : Bool := ((!a) && b) || (((!a) || b) && c)

theorem full_subtractor_value (a b c : Bool) :
    bitValue a+2*bitValue (borrowBit a b c)=bitValue (sumBit a b c)+bitValue b+bitValue c := by
  cases a <;> cases b <;> cases c <;> decide

def subtractRaw : List Bool → List Bool → Bool → List Bool×Bool
  | [],[],c => ([],c)
  | x::xs,[],c => let q := subtractRaw xs [] (borrowBit x false c); (sumBit x false c::q.1,q.2)
  | [],y::ys,c => let q := subtractRaw [] ys (borrowBit false y c); (sumBit false y c::q.1,q.2)
  | x::xs,y::ys,c => let q := subtractRaw xs ys (borrowBit x y c); (sumBit x y c::q.1,q.2)

def subBits (a b : List Bool) : List Bool :=
  let q := subtractRaw a b false
  if q.2 then [] else q.1

theorem subtractRaw_length (a b : List Bool) (c : Bool) :
    (subtractRaw a b c).1.length=max a.length b.length := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil => simp [subtractRaw]
    | cons y ys ih => have hi := ih (borrowBit false y c); simp only [subtractRaw,List.length_cons,List.length_nil] at *; omega
  | cons x xs ih =>
    cases b with
    | nil => have hi := ih [] (borrowBit x false c); simp only [subtractRaw,List.length_cons,List.length_nil] at *; omega
    | cons y ys => have hi := ih ys (borrowBit x y c); simp only [subtractRaw,List.length_cons] at *; omega

theorem decode_lt_power (a : List Bool) : decode a<2^a.length := by
  induction a with
  | nil => simp [decode_nil]
  | cons x xs ih =>
    rw [decode_cons,List.length_cons,pow_succ]
    have hx : bitValue x ≤ 1 := by cases x <;> decide
    omega

theorem subtractRaw_balance (a b : List Bool) (c : Bool) :
    decode a+2^(subtractRaw a b c).1.length*bitValue (subtractRaw a b c).2=
      decode (subtractRaw a b c).1+decode b+bitValue c := by
  have lift (av bv rv width final x y ci borrow result : Nat)
      (hi : av+width*final=rv+bv+borrow)
      (hb : x+2*borrow=result+y+ci) :
      x+2*av+(width*2)*final=result+2*rv+(y+2*bv)+ci := by nlinarith
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil => simp [subtractRaw,decode_nil]
    | cons y ys ih =>
      have hi := ih (borrowBit false y c)
      have hb := full_subtractor_value false y c
      simpa only [subtractRaw,decode_cons,decode_nil,List.length_cons,pow_succ,bitValue_false,Nat.zero_add,Nat.mul_zero] using
        lift 0 (decode ys) _ _ _ 0 (bitValue y) (bitValue c) _ _ hi hb
  | cons x xs ih =>
    cases b with
    | nil =>
      have hi := ih [] (borrowBit x false c)
      have hb := full_subtractor_value x false c
      simpa only [subtractRaw,decode_cons,decode_nil,List.length_cons,pow_succ,bitValue_false,Nat.zero_add,Nat.mul_zero,Nat.add_zero] using
        lift (decode xs) 0 _ _ _ (bitValue x) 0 (bitValue c) _ _ hi hb
    | cons y ys =>
      have hi := ih ys (borrowBit x y c)
      have hb := full_subtractor_value x y c
      simpa only [subtractRaw,decode_cons,List.length_cons,pow_succ] using
        lift (decode xs) (decode ys) _ _ _ (bitValue x) (bitValue y) (bitValue c) _ _ hi hb

theorem subBits_value (a b : List Bool) : decode (subBits a b)=decode a-decode b := by
  have h := subtractRaw_balance a b false
  have bound := decode_lt_power (subtractRaw a b false).1
  unfold subBits
  cases hb : (subtractRaw a b false).2 <;> simp only [hb,ite_true,ite_false,bitValue,Bool.false_eq_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero,decode_nil] at * <;> omega

theorem subBits_length (a b : List Bool) : (subBits a b).length ≤ max a.length b.length := by
  dsimp only [subBits]
  split
  · simp only [List.length_nil]; omega
  · exact le_of_eq (subtractRaw_length a b false)

def compareFinish (x y : Bool) (q : Bool×Bool) : Bool×Bool :=
  if q.2 then ((!x)&&y,x==y) else (q.1,false)

def compareBits : List Bool → List Bool → Bool×Bool
  | [],[] => (false,true)
  | x::xs,[] => compareFinish x false (compareBits xs [])
  | [],y::ys => compareFinish false y (compareBits [] ys)
  | x::xs,y::ys => compareFinish x y (compareBits xs ys)

theorem compareFinish_spec (x y : Bool) (a b : Nat) (q : Bool×Bool)
    (h : (q.1=true ↔ a<b) ∧ (q.2=true ↔ a=b)) :
    ((compareFinish x y q).1=true ↔ bitValue x+2*a<bitValue y+2*b) ∧
      ((compareFinish x y q).2=true ↔ bitValue x+2*a=bitValue y+2*b) := by
  rcases q with ⟨lt,eq⟩
  cases lt <;> cases eq <;> cases x <;> cases y <;> simp [compareFinish,bitValue] at * <;> omega

theorem compareBits_spec (a b : List Bool) :
    ((compareBits a b).1=true ↔ decode a<decode b) ∧
      ((compareBits a b).2=true ↔ decode a=decode b) := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => simp [compareBits,decode_nil]
    | cons y ys ih =>
      have h := compareFinish_spec false y 0 (decode ys) (compareBits [] ys) ih
      simpa only [compareBits,decode_cons,bitValue_false,Nat.mul_zero,Nat.zero_add,decode_nil] using h
  | cons x xs ih =>
    cases b with
    | nil =>
      have h := compareFinish_spec x false (decode xs) 0 (compareBits xs []) (ih [])
      simpa only [compareBits,decode_cons,bitValue_false,Nat.mul_zero,Nat.zero_add,decode_nil] using h
    | cons y ys =>
      simpa only [compareBits,decode_cons] using compareFinish_spec x y (decode xs) (decode ys) (compareBits xs ys) (ih ys)

def leFlag (a b : List Bool) : Bool := (compareBits a b).1 || (compareBits a b).2

theorem leFlag_spec (a b : List Bool) : leFlag a b=true ↔ decode a≤decode b := by
  unfold leFlag
  rw [Bool.or_eq_true,(compareBits_spec a b).1,(compareBits_spec a b).2]
  omega

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryAddProgram16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14

def addCarryStep : Expr :=
  .pair (table3Expr sumBit (headExpr 0) (headExpr 1) (.var 2))
    (.call 400 [tailExpr 0,tailExpr 1,table3Expr carryBit (headExpr 0) (headExpr 1) (.var 2)])

def addCarryBody : Expr :=
  .ite (.isnil (.var 0))
    (.ite (.isnil (.var 1)) (.ite (.var 2) (.pair (.lit 1) .nil) .nil) addCarryStep)
    addCarryStep

theorem addCarry_no_scalar : noScalar addCarryBody=true := by decide

theorem add_step_execution (p : Program) (hp : lookup p 400=some addCarryBody)
    (a b : List Bool) (c : Bool) (B : Nat)
    (rec : ∃ tr, Eval p [wordVal (tailBits a),wordVal (tailBits b),boolVal (carryBit (headBit a) (headBit b) c)]
      addCarryBody (wordVal (addCarry (tailBits a) (tailBits b) (carryBit (headBit a) (headBit b) c))) tr ∧ tr ≤ B) :
    ∃ t, Eval p [wordVal a,wordVal b,boolVal c] addCarryStep
      (wordVal (sumBit (headBit a) (headBit b) c::addCarry (tailBits a) (tailBits b) (carryBit (headBit a) (headBit b) c))) t ∧
      t ≤ B+p.length+150 := by
  let env := [wordVal a,wordVal b,boolVal c]
  obtain ⟨tx,ex,bx⟩ := head_execution p env 0 a rfl
  obtain ⟨ty,ey,byy⟩ := head_execution p env 1 b rfl
  have ec : Eval p env (.var 2) (boolVal c) 3 := Eval.var rfl
  obtain ⟨ts,es,bs⟩ := table3_execution p env sumBit _ _ _ _ _ _ _ _ _ ex ey ec
  obtain ⟨tc,ee,bc⟩ := table3_execution p env carryBit _ _ _ _ _ _ _ _ _ ex ey ec
  obtain ⟨ta,ea,ba⟩ := tail_execution p env 0 a rfl
  obtain ⟨tb,eb,bb⟩ := tail_execution p env 1 b rfl
  obtain ⟨tr,er,br⟩ := rec
  have argv := Evals.cons ea (Evals.cons eb (Evals.cons ee (Evals.nil env)))
  have recursive := Eval.call argv hp er
  exact ⟨_,Eval.pair es recursive,by omega⟩

theorem add_wrap_execution (p : Program) (a b : List Bool) (c : Bool)
    (v : Value) (t : Nat) (e : Eval p [wordVal a,wordVal b,boolVal c] addCarryStep v t)
    (h : a≠[] ∨ b≠[]) :
    ∃ u, Eval p [wordVal a,wordVal b,boolVal c] addCarryBody v u ∧ u ≤ t+10 := by
  cases a with
  | nil =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have test0 : Eval p [wordVal [],wordVal (y::ys),boolVal c] (.isnil (.var 0)) (.nat 1) 2 :=
        Eval.isnil_nil (Eval.var rfl)
      have test1 : Eval p [wordVal [],wordVal (y::ys),boolVal c] (.isnil (.var 1)) (.nat 0) 3 :=
        Eval.isnil_pair (Eval.var rfl)
      have inner := Eval.ite_zero (yes := Expr.ite (.var 2) (.pair (.lit 1) .nil) .nil) test1 e
      exact ⟨_,Eval.ite_pos (by decide : (1 : Nat)≠0) test0 inner,by simp only [Nat.size_one]; omega⟩
  | cons x xs =>
    have test : Eval p [wordVal (x::xs),wordVal b,boolVal c] (.isnil (.var 0)) (.nat 0) 2 :=
      Eval.isnil_pair (Eval.var rfl)
    exact ⟨_,Eval.ite_zero test e,by omega⟩

theorem addCarry_execution (p : Program) (hp : lookup p 400=some addCarryBody)
    (a b : List Bool) (c : Bool) :
    ∃ t, Eval p [wordVal a,wordVal b,boolVal c] addCarryBody (wordVal (addCarry a b c)) t ∧
      t ≤ (p.length+200)*(a.length+b.length+1) := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil =>
      have first : Eval p [wordVal [],wordVal [],boolVal c] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
      have second : Eval p [wordVal [],wordVal [],boolVal c] (.isnil (.var 1)) (.nat 1) 3 := Eval.isnil_nil (Eval.var rfl)
      have flag : Eval p [wordVal [],wordVal [],boolVal c] (.var 2) (boolVal c) 3 := Eval.var rfl
      cases c with
      | false =>
        have last := Eval.ite_zero (yes := Expr.pair (.lit 1) .nil) flag (Eval.nil _)
        have middle := Eval.ite_pos (no := addCarryStep) (by decide : (1 : Nat)≠0) second last
        have outer := Eval.ite_pos (no := addCarryStep) (by decide : (1 : Nat)≠0) first middle
        refine ⟨14,?_,by simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega⟩
        simpa [addCarry,wordVal,boolVal,listVal,Nat.size_one] using outer
      | true =>
        have last := Eval.ite_pos (no := Expr.nil) (by decide : (1 : Nat)≠0) flag (Eval.pair (Eval.lit _ 1) (Eval.nil _))
        have middle := Eval.ite_pos (no := addCarryStep) (by decide : (1 : Nat)≠0) second last
        have outer := Eval.ite_pos (no := addCarryStep) (by decide : (1 : Nat)≠0) first middle
        refine ⟨18,?_,by simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega⟩
        simpa [addCarry,wordVal,boolVal,listVal,Nat.size_one] using outer
    | cons y ys ih =>
      obtain ⟨t,et,bt⟩ := add_step_execution p hp [] (y::ys) c _ (ih (carryBit false y c))
      obtain ⟨u,eu,bu⟩ := add_wrap_execution p [] (y::ys) c _ t et (Or.inr (by simp))
      refine ⟨u,?_,?_⟩
      · simpa only [addCarry,headBit,tailBits] using eu
      · simp only [List.length_nil,List.length_cons,Nat.zero_add,Nat.mul_add,Nat.mul_one] at bt ⊢
        omega
  | cons x xs ih =>
    cases b with
    | nil =>
      obtain ⟨t,et,bt⟩ := add_step_execution p hp (x::xs) [] c _ (ih [] (carryBit x false c))
      obtain ⟨u,eu,bu⟩ := add_wrap_execution p (x::xs) [] c _ t et (Or.inl (by simp))
      refine ⟨u,?_,?_⟩
      · simpa only [addCarry,headBit,tailBits] using eu
      · simp only [List.length_nil,List.length_cons,Nat.add_zero,Nat.mul_add,Nat.mul_one] at bt ⊢
        omega
    | cons y ys =>
      obtain ⟨t,et,bt⟩ := add_step_execution p hp (x::xs) (y::ys) c _ (ih ys (carryBit x y c))
      obtain ⟨u,eu,bu⟩ := add_wrap_execution p (x::xs) (y::ys) c _ t et (Or.inl (by simp))
      refine ⟨u,?_,?_⟩
      · simpa only [addCarry,headBit,tailBits] using eu
      · simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at bt ⊢
        omega

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinarySubProgram16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14

def subtractVal (q : List Bool×Bool) : Value := .pair (wordVal q.1) (boolVal q.2)
def subtractFinishExpr : Expr :=
  .pair (.pair (table3Expr sumBit (headExpr 1) (headExpr 2) (.var 3)) (.fst (.var 0)))
    (.snd (.var 0))
def subtractStep : Expr :=
  .letE (.call 407 [tailExpr 0,tailExpr 1,table3Expr borrowBit (headExpr 0) (headExpr 1) (.var 2)])
    subtractFinishExpr
def subtractRawBody : Expr := wordsBody (.pair .nil (.var 2)) subtractStep
def subBody : Expr :=
  .letE (.call 407 [.var 0,.var 1,.lit 0])
    (.ite (.snd (.var 0)) .nil (.fst (.var 0)))

theorem subtract_raw_no_scalar : noScalar subtractRawBody=true := by decide
theorem sub_no_scalar : noScalar subBody=true := by decide

theorem subtract_finish_execution (p : Program) (a b : List Bool) (c : Bool) (q : List Bool×Bool) :
    ∃ t, Eval p [subtractVal q,wordVal a,wordVal b,boolVal c] subtractFinishExpr
      (subtractVal (sumBit (headBit a) (headBit b) c::q.1,q.2)) t ∧ t ≤ 100 := by
  let env := [subtractVal q,wordVal a,wordVal b,boolVal c]
  obtain ⟨tx,ex,bx⟩ := head_execution p env 1 a rfl
  obtain ⟨ty,ey,byy⟩ := head_execution p env 2 b rfl
  have ec : Eval p env (.var 3) (boolVal c) 4 := Eval.var rfl
  obtain ⟨ts,es,bs⟩ := table3_execution p env sumBit _ _ _ _ _ _ _ _ _ ex ey ec
  have left : Eval p env (.fst (.var 0)) (wordVal q.1) 2 := Eval.fst (Eval.var rfl)
  have right : Eval p env (.snd (.var 0)) (boolVal q.2) 2 := Eval.snd (Eval.var rfl)
  exact ⟨_,Eval.pair (Eval.pair es left) right,by omega⟩

theorem subtract_step_execution (p : Program) (hp : lookup p 407=some subtractRawBody)
    (a b : List Bool) (c : Bool) (B : Nat)
    (rec : ∃ tr, Eval p [wordVal (tailBits a),wordVal (tailBits b),boolVal (borrowBit (headBit a) (headBit b) c)]
      subtractRawBody (subtractVal (subtractRaw (tailBits a) (tailBits b) (borrowBit (headBit a) (headBit b) c))) tr ∧ tr ≤ B) :
    ∃ t, Eval p [wordVal a,wordVal b,boolVal c] subtractStep
      (subtractVal (sumBit (headBit a) (headBit b) c::
        (subtractRaw (tailBits a) (tailBits b) (borrowBit (headBit a) (headBit b) c)).1,
        (subtractRaw (tailBits a) (tailBits b) (borrowBit (headBit a) (headBit b) c)).2)) t ∧
      t ≤ B+p.length+200 := by
  let env := [wordVal a,wordVal b,boolVal c]
  obtain ⟨tx,ex,bx⟩ := head_execution p env 0 a rfl
  obtain ⟨ty,ey,byy⟩ := head_execution p env 1 b rfl
  have ec : Eval p env (.var 2) (boolVal c) 3 := Eval.var rfl
  obtain ⟨tc,ee,bc⟩ := table3_execution p env borrowBit _ _ _ _ _ _ _ _ _ ex ey ec
  obtain ⟨ta,ea,ba⟩ := tail_execution p env 0 a rfl
  obtain ⟨tb,eb,bb⟩ := tail_execution p env 1 b rfl
  obtain ⟨tr,er,br⟩ := rec
  have recursive := Eval.call (Evals.cons ea (Evals.cons eb (Evals.cons ee (Evals.nil env)))) hp er
  obtain ⟨tf,ef,bf⟩ := subtract_finish_execution p a b c
    (subtractRaw (tailBits a) (tailBits b) (borrowBit (headBit a) (headBit b) c))
  exact ⟨_,Eval.letE recursive ef,by omega⟩

theorem subtractRaw_execution (p : Program) (hp : lookup p 407=some subtractRawBody)
    (a b : List Bool) (c : Bool) :
    ∃ t, Eval p [wordVal a,wordVal b,boolVal c] subtractRawBody (subtractVal (subtractRaw a b c)) t ∧
      t ≤ (p.length+250)*(a.length+b.length+1) := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil =>
      have base : Eval p [wordVal [],wordVal [],boolVal c] (.pair .nil (.var 2)) (subtractVal ([],c)) 5 :=
        Eval.pair (Eval.nil _) (Eval.var rfl)
      obtain ⟨t,et,bt⟩ := words_empty_execution p [boolVal c] _ _ _ 5 base
      refine ⟨t,?_,by simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega⟩
      simpa only [subtractRawBody,subtractRaw] using et
    | cons y ys ih =>
      obtain ⟨t,et,bt⟩ := subtract_step_execution p hp [] (y::ys) c _ (ih (borrowBit false y c))
      obtain ⟨u,eu,bu⟩ := words_nonempty_execution p [] (y::ys) [boolVal c] _ _ _ t et (Or.inr (by simp))
      refine ⟨u,?_,?_⟩
      · simpa only [subtractRawBody,subtractRaw,headBit,tailBits] using eu
      · simp only [List.length_nil,List.length_cons,Nat.zero_add,Nat.mul_add,Nat.mul_one] at bt ⊢; omega
  | cons x xs ih =>
    cases b with
    | nil =>
      obtain ⟨t,et,bt⟩ := subtract_step_execution p hp (x::xs) [] c _ (ih [] (borrowBit x false c))
      obtain ⟨u,eu,bu⟩ := words_nonempty_execution p (x::xs) [] [boolVal c] _ _ _ t et (Or.inl (by simp))
      refine ⟨u,?_,?_⟩
      · simpa only [subtractRawBody,subtractRaw,headBit,tailBits] using eu
      · simp only [List.length_nil,List.length_cons,Nat.add_zero,Nat.mul_add,Nat.mul_one] at bt ⊢; omega
    | cons y ys =>
      obtain ⟨t,et,bt⟩ := subtract_step_execution p hp (x::xs) (y::ys) c _ (ih ys (borrowBit x y c))
      obtain ⟨u,eu,bu⟩ := words_nonempty_execution p (x::xs) (y::ys) [boolVal c] _ _ _ t et (Or.inl (by simp))
      refine ⟨u,?_,?_⟩
      · simpa only [subtractRawBody,subtractRaw,headBit,tailBits] using eu
      · simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at bt ⊢; omega

theorem sub_execution (p : Program) (hp : lookup p 407=some subtractRawBody) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] subBody (wordVal (subBits a b)) t ∧
      t ≤ 2*(p.length+300)*(a.length+b.length+1) := by
  obtain ⟨t,et,bt⟩ := subtractRaw_execution p hp a b false
  let q := subtractRaw a b false
  let env := [subtractVal q,wordVal a,wordVal b]
  have zero : Eval p [wordVal a,wordVal b] (.lit 0) (boolVal false) 1 := by
    simpa only [boolVal,Nat.size_zero] using Eval.lit (p := p) [wordVal a,wordVal b] 0
  have argv : Evals p [wordVal a,wordVal b] [.var 0,.var 1,.lit 0] [wordVal a,wordVal b,boolVal false] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons zero (Evals.nil _)))
  have call := Eval.call argv hp et
  have flag : Eval p env (.snd (.var 0)) (boolVal q.2) 2 := Eval.snd (Eval.var rfl)
  cases hq : q.2 with
  | false =>
    have ret := Eval.ite_zero (yes := Expr.nil) (by simpa only [hq,boolVal] using flag)
      (Eval.fst (Eval.var (p := p) (rfl : env[0]?=some (subtractVal q))))
    have value : wordVal (subBits a b)=wordVal q.1 := by
      change wordVal (if q.2 then [] else q.1)=wordVal q.1
      rw [hq]; rfl
    refine ⟨t+p.length+15,?_,?_⟩
    · rw [value]
      convert Eval.letE call ret using 1 <;> (try simp only [subBody]) <;> omega
    · simp only [Nat.mul_add,Nat.mul_one] at bt ⊢; nlinarith
  | true =>
    have ret := Eval.ite_pos (no := Expr.fst (.var 0)) (by decide : (1 : Nat)≠0)
      (by simpa only [hq,boolVal] using flag) (Eval.nil (p := p) env)
    have value : wordVal (subBits a b)=.nil := by
      change wordVal (if q.2 then [] else q.1)=.nil
      rw [hq]; rfl
    refine ⟨t+p.length+15,?_,?_⟩
    · rw [value]
      convert Eval.letE call ret using 1 <;> (try simp only [subBody,Nat.size_one]) <;> omega
    · simp only [Nat.size_one,Nat.mul_add,Nat.mul_one] at bt ⊢; nlinarith

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryCompareProgram16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14

def compareVal (q : Bool×Bool) : Value := .pair (boolVal q.1) (boolVal q.2)
def compareFinishExpr : Expr :=
  .ite (.snd (.var 0))
    (.pair (table3Expr (fun x y _ => (!x)&&y) (headExpr 1) (headExpr 2) (.lit 0))
      (table3Expr (fun x y _ => x==y) (headExpr 1) (headExpr 2) (.lit 0)))
    (.pair (.fst (.var 0)) (.lit 0))
def compareStep : Expr := .letE (.call 402 [tailExpr 0,tailExpr 1]) compareFinishExpr
def compareBody : Expr := wordsBody (.pair (.lit 0) (.lit 1)) compareStep
def eqBody : Expr := .snd (.call 402 [.var 0,.var 1])
def ltBody : Expr := .fst (.call 402 [.var 0,.var 1])
def leBody : Expr := .letE (.call 402 [.var 0,.var 1])
  (.ite (.fst (.var 0)) (.lit 1) (.snd (.var 0)))

theorem compare_no_scalar : noScalar compareBody=true := by decide
theorem eq_no_scalar : noScalar eqBody=true := by decide
theorem lt_no_scalar : noScalar ltBody=true := by decide
theorem le_no_scalar : noScalar leBody=true := by decide

theorem compare_finish_execution (p : Program) (a b : List Bool) (q : Bool×Bool) :
    ∃ t, Eval p [compareVal q,wordVal a,wordVal b] compareFinishExpr
      (compareVal (compareFinish (headBit a) (headBit b) q)) t ∧ t ≤ 100 := by
  let env := [compareVal q,wordVal a,wordVal b]
  obtain ⟨tx,ex,bx⟩ := head_execution p env 1 a rfl
  obtain ⟨ty,ey,byy⟩ := head_execution p env 2 b rfl
  have ez : Eval p env (.lit 0) (boolVal false) 1 := by
    simpa only [boolVal,Nat.size_zero] using Eval.lit (p := p) env 0
  obtain ⟨tl,el,bl⟩ := table3_execution p env (fun x y _ => (!x)&&y) _ _ _ _ _ _ _ _ _ ex ey ez
  obtain ⟨te,ee,be⟩ := table3_execution p env (fun x y _ => x==y) _ _ _ _ _ _ _ _ _ ex ey ez
  have condition : Eval p env (.snd (.var 0)) (boolVal q.2) 2 := Eval.snd (Eval.var rfl)
  cases hq : q.2 with
  | false =>
    have proj : Eval p env (.fst (.var 0)) (boolVal q.1) 2 := Eval.fst (Eval.var rfl)
    have ret := Eval.pair proj (Eval.lit env 0)
    have result := Eval.ite_zero (yes := Expr.pair
      (table3Expr (fun x y _ => (!x)&&y) (headExpr 1) (headExpr 2) (.lit 0))
      (table3Expr (fun x y _ => x==y) (headExpr 1) (headExpr 2) (.lit 0)))
      (by simpa only [hq,boolVal] using condition) ret
    refine ⟨7,?_,by decide⟩
    simpa [compareFinishExpr,compareVal,compareFinish,hq,boolVal,env,Nat.size_zero] using result
  | true =>
    have result := Eval.ite_pos (no := Expr.pair (.fst (.var 0)) (.lit 0))
      (by decide : (1 : Nat)≠0) (by simpa only [hq,boolVal] using condition) (Eval.pair el ee)
    refine ⟨tl+te+5,?_,by omega⟩
    convert result using 1 <;> (try simp only [compareFinishExpr,compareVal,compareFinish,hq,ite_true,Nat.size_one]) <;> omega

theorem compare_step_execution (p : Program) (hp : lookup p 402=some compareBody)
    (a b : List Bool) (B : Nat)
    (rec : ∃ tr, Eval p [wordVal (tailBits a),wordVal (tailBits b)] compareBody
      (compareVal (compareBits (tailBits a) (tailBits b))) tr ∧ tr ≤ B) :
    ∃ t, Eval p [wordVal a,wordVal b] compareStep
      (compareVal (compareFinish (headBit a) (headBit b) (compareBits (tailBits a) (tailBits b)))) t ∧
      t ≤ B+p.length+150 := by
  let env := [wordVal a,wordVal b]
  obtain ⟨ta,ea,ba⟩ := tail_execution p env 0 a rfl
  obtain ⟨tb,eb,bb⟩ := tail_execution p env 1 b rfl
  obtain ⟨tr,er,br⟩ := rec
  have call := Eval.call (Evals.cons ea (Evals.cons eb (Evals.nil env))) hp er
  obtain ⟨tf,ef,bf⟩ := compare_finish_execution p a b (compareBits (tailBits a) (tailBits b))
  exact ⟨_,Eval.letE call ef,by omega⟩

theorem compare_execution (p : Program) (hp : lookup p 402=some compareBody) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] compareBody (compareVal (compareBits a b)) t ∧
      t ≤ (p.length+200)*(a.length+b.length+1) := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil =>
      have base : Eval p [wordVal [],wordVal []] (.pair (.lit 0) (.lit 1)) (compareVal (false,true)) 4 := by
        simpa only [compareVal,boolVal,Nat.size_zero,Nat.size_one,Nat.reduceAdd] using
          Eval.pair (Eval.lit (p := p) [wordVal [],wordVal []] 0) (Eval.lit _ 1)
      obtain ⟨t,et,bt⟩ := words_empty_execution p [] _ _ _ 4 base
      refine ⟨t,?_,by simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega⟩
      simpa only [compareBody,compareBits] using et
    | cons y ys ih =>
      obtain ⟨t,et,bt⟩ := compare_step_execution p hp [] (y::ys) _ ih
      obtain ⟨u,eu,bu⟩ := words_nonempty_execution p [] (y::ys) [] _ _ _ t et (Or.inr (by simp))
      refine ⟨u,?_,?_⟩
      · simpa only [compareBody,compareBits,headBit,tailBits] using eu
      · simp only [List.length_nil,List.length_cons,Nat.zero_add,Nat.mul_add,Nat.mul_one] at bt ⊢; omega
  | cons x xs ih =>
    cases b with
    | nil =>
      obtain ⟨t,et,bt⟩ := compare_step_execution p hp (x::xs) [] _ (ih [])
      obtain ⟨u,eu,bu⟩ := words_nonempty_execution p (x::xs) [] [] _ _ _ t et (Or.inl (by simp))
      refine ⟨u,?_,?_⟩
      · simpa only [compareBody,compareBits,headBit,tailBits] using eu
      · simp only [List.length_nil,List.length_cons,Nat.add_zero,Nat.mul_add,Nat.mul_one] at bt ⊢; omega
    | cons y ys =>
      obtain ⟨t,et,bt⟩ := compare_step_execution p hp (x::xs) (y::ys) _ (ih ys)
      obtain ⟨u,eu,bu⟩ := words_nonempty_execution p (x::xs) (y::ys) [] _ _ _ t et (Or.inl (by simp))
      refine ⟨u,?_,?_⟩
      · simpa only [compareBody,compareBits,headBit,tailBits] using eu
      · simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at bt ⊢; omega

theorem eq_execution (p : Program) (hp : lookup p 402=some compareBody) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] eqBody (boolVal (compareBits a b).2) t ∧
      t ≤ 2*(p.length+250)*(a.length+b.length+1) := by
  obtain ⟨t,et,bt⟩ := compare_execution p hp a b
  have argv : Evals p [wordVal a,wordVal b] [.var 0,.var 1] [wordVal a,wordVal b] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  exact ⟨_,Eval.snd (Eval.call argv hp et),by simp only [Nat.mul_add,Nat.mul_one] at bt ⊢; nlinarith⟩

theorem lt_execution (p : Program) (hp : lookup p 402=some compareBody) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] ltBody (boolVal (compareBits a b).1) t ∧
      t ≤ 2*(p.length+250)*(a.length+b.length+1) := by
  obtain ⟨t,et,bt⟩ := compare_execution p hp a b
  have argv : Evals p [wordVal a,wordVal b] [.var 0,.var 1] [wordVal a,wordVal b] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  exact ⟨_,Eval.fst (Eval.call argv hp et),by simp only [Nat.mul_add,Nat.mul_one] at bt ⊢; nlinarith⟩

theorem le_execution (p : Program) (hp : lookup p 402=some compareBody) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] leBody (boolVal (leFlag a b)) t ∧
      t ≤ 2*(p.length+250)*(a.length+b.length+1) := by
  obtain ⟨t,et,bt⟩ := compare_execution p hp a b
  let q := compareBits a b
  let env := [compareVal q,wordVal a,wordVal b]
  have argv : Evals p [wordVal a,wordVal b] [.var 0,.var 1] [wordVal a,wordVal b] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have call := Eval.call argv hp et
  have cond : Eval p env (.fst (.var 0)) (boolVal q.1) 2 := Eval.fst (Eval.var rfl)
  cases hq : q.1 with
  | false =>
    have last := Eval.ite_zero (yes := Expr.lit 1) (by simpa only [hq,boolVal] using cond)
      (Eval.snd (Eval.var (p := p) (rfl : env[0]?=some (compareVal q))))
    have value : boolVal (leFlag a b)=boolVal q.2 := by
      congr 1
      change (q.1 || q.2)=q.2
      simp only [hq,Bool.false_or]
    refine ⟨t+p.length+13,?_,?_⟩
    · rw [value]
      convert Eval.letE call last using 1 <;> (try simp only [leBody]) <;> omega
    · simp only [Nat.mul_add,Nat.mul_one] at bt ⊢; nlinarith
  | true =>
    have last := Eval.ite_pos (no := Expr.snd (.var 0)) (by decide : (1 : Nat)≠0)
      (by simpa only [hq,boolVal] using cond) (Eval.lit (p := p) env 1)
    have value : boolVal (leFlag a b)=.nat 1 := by
      change boolVal (q.1 || q.2)=.nat 1
      simp only [hq,Bool.true_or,boolVal,ite_true]
    refine ⟨t+p.length+14,?_,?_⟩
    · rw [value]
      convert Eval.letE call last using 1 <;> (try simp only [leBody,Nat.size_one]) <;> omega
    · simp only [Nat.size_one,Nat.mul_add,Nat.mul_one] at bt ⊢; nlinarith

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryBasicOps16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14

def eqWordBody : Expr := .pair (.call 403 [.var 0,.var 1]) .nil
def leWordBody : Expr := .pair (.call 404 [.var 0,.var 1]) .nil
def ltWordBody : Expr := .pair (.call 405 [.var 0,.var 1]) .nil
def addBody : Expr := .call 400 [.var 0,.var 1,.lit 0]

def basicEntries : Program := [
  (400,addCarryBody),(401,subBody),(402,compareBody),(403,eqBody),(404,leBody),(405,ltBody),
  (407,subtractRawBody),(408,eqWordBody),(409,leWordBody),(410,ltWordBody),(411,addBody)]

structure BasicCode (p : Program) : Prop where
  h400 : lookup p 400=some addCarryBody
  h402 : lookup p 402=some compareBody
  h403 : lookup p 403=some eqBody
  h404 : lookup p 404=some leBody
  h405 : lookup p 405=some ltBody
  h407 : lookup p 407=some subtractRawBody

theorem basic_closed_code : BasicCode basicEntries := by constructor <;> rfl
theorem basic_no_scalar : basicEntries.all (fun e => noScalar e.2)=true := by decide
theorem basic_labels_unique : (basicEntries.map Prod.fst).Nodup := by decide

theorem bitValue_of_flag (b : Bool) (P : Prop) [Decidable P] (h : b=true ↔ P) :
    bitValue b=(if P then 1 else 0) := by cases b <;> simp_all [bitValue]

theorem eq_word_value (a b : List Bool) : decode [(compareBits a b).2]=evalOp .eq (decode a) (decode b) := by
  simp only [decode_cons,decode_nil,Nat.mul_zero,Nat.add_zero,evalOp]
  exact bitValue_of_flag _ _ (compareBits_spec a b).2

theorem le_word_value (a b : List Bool) : decode [leFlag a b]=evalOp .le (decode a) (decode b) := by
  simp only [decode_cons,decode_nil,Nat.mul_zero,Nat.add_zero,evalOp]
  exact bitValue_of_flag _ _ (leFlag_spec a b)

theorem lt_word_value (a b : List Bool) : decode [(compareBits a b).1]=evalOp .lt (decode a) (decode b) := by
  simp only [decode_cons,decode_nil,Nat.mul_zero,Nat.add_zero,evalOp]
  exact bitValue_of_flag _ _ (compareBits_spec a b).1

theorem add_word_value (a b : List Bool) : decode (addBits a b)=evalOp .add (decode a) (decode b) :=
  addBits_value a b

theorem sub_word_value (a b : List Bool) : decode (subBits a b)=evalOp .sub (decode a) (decode b) :=
  subBits_value a b

theorem eq_word_execution (p : Program) (code : BasicCode p) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] eqWordBody (wordVal [(compareBits a b).2]) t ∧
      t ≤ 4*(p.length+400)*(a.length+b.length+1) := by
  obtain ⟨t,et,bt⟩ := eq_execution p code.h402 a b
  have argv : Evals p [wordVal a,wordVal b] [.var 0,.var 1] [wordVal a,wordVal b] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  exact ⟨_,Eval.pair (Eval.call argv code.h403 et) (Eval.nil _),by nlinarith⟩

theorem le_word_execution (p : Program) (code : BasicCode p) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] leWordBody (wordVal [leFlag a b]) t ∧
      t ≤ 4*(p.length+400)*(a.length+b.length+1) := by
  obtain ⟨t,et,bt⟩ := le_execution p code.h402 a b
  have argv : Evals p [wordVal a,wordVal b] [.var 0,.var 1] [wordVal a,wordVal b] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  exact ⟨_,Eval.pair (Eval.call argv code.h404 et) (Eval.nil _),by nlinarith⟩

theorem lt_word_execution (p : Program) (code : BasicCode p) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] ltWordBody (wordVal [(compareBits a b).1]) t ∧
      t ≤ 4*(p.length+400)*(a.length+b.length+1) := by
  obtain ⟨t,et,bt⟩ := lt_execution p code.h402 a b
  have argv : Evals p [wordVal a,wordVal b] [.var 0,.var 1] [wordVal a,wordVal b] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  exact ⟨_,Eval.pair (Eval.call argv code.h405 et) (Eval.nil _),by nlinarith⟩

theorem add_word_execution (p : Program) (code : BasicCode p) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] addBody (wordVal (addBits a b)) t ∧
      t ≤ 4*(p.length+400)*(a.length+b.length+1) := by
  obtain ⟨t,et,bt⟩ := addCarry_execution p code.h400 a b false
  have zero : Eval p [wordVal a,wordVal b] (.lit 0) (boolVal false) 1 := by
    simpa only [boolVal,Nat.size_zero] using Eval.lit (p := p) [wordVal a,wordVal b] 0
  have argv : Evals p [wordVal a,wordVal b] [.var 0,.var 1,.lit 0] [wordVal a,wordVal b,boolVal false] 8 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons zero (Evals.nil _)))
  exact ⟨_,Eval.call argv code.h400 et,by nlinarith⟩

theorem sub_word_execution (p : Program) (code : BasicCode p) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] subBody (wordVal (subBits a b)) t ∧
      t ≤ 4*(p.length+400)*(a.length+b.length+1) := by
  obtain ⟨t,et,bt⟩ := sub_execution p code.h407 a b
  exact ⟨t,et,by nlinarith⟩

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryProductBodies16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14

-- All dynamic arithmetic is performed by bit-list calls, never by .bin.
def mulBody16 : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.letE (.call 450 [.snd (.var 0),.var 1])
      (.ite (.fst (.var 1))
        (.call 400 [.var 2,.pair (.lit 0) (.var 0),.lit 0])
        (.call 400 [.nil,.pair (.lit 0) (.var 0),.lit 0])))

def divCoreBody16 : Expr :=
  .ite (.isnil (.var 0)) (.pair .nil .nil)
    (.letE (.call 451 [.snd (.var 0),.var 1])
      (.letE (.pair (.fst (.var 1)) (.snd (.var 0)))
        (.letE (.call 404 [.var 3,.var 0])
          (.ite (.var 0)
            (.pair (.pair (.lit 1) (.fst (.var 2))) (.call 401 [.var 1,.var 4]))
            (.pair (.pair (.lit 0) (.fst (.var 2))) (.var 1))))))

-- Nat.div by zero is zero and Nat.mod by zero preserves the dividend.
def divModBody16 : Expr :=
  .letE (.call 403 [.var 1,.nil])
    (.ite (.var 0) (.pair .nil (.var 1)) (.call 451 [.var 1,.var 2]))

def divBody16 : Expr := .fst (.call 452 [.var 0,.var 1])
def modBody16 : Expr := .snd (.call 452 [.var 0,.var 1])

def productEntries16 : Program :=
  [(450,mulBody16),(451,divCoreBody16),(452,divModBody16),(453,divBody16),(454,modBody16)]

theorem product_bodies_no_scalar16 :
    noScalar mulBody16=true ∧ noScalar divCoreBody16=true ∧
      noScalar divModBody16=true ∧ noScalar divBody16=true ∧ noScalar modBody16=true := by decide

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryProducts16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14
set_option maxHeartbeats 1500000

def mulBits16 : List Bool → List Bool → List Bool
  | [],_ => []
  | x::xs,b => addCarry (if x then b else []) (false::mulBits16 xs b) false

theorem mulBits_value16 (a b : List Bool) : decode (mulBits16 a b)=decode a*decode b := by
  induction a with
  | nil => simp [mulBits16,decode_nil]
  | cons x xs ih =>
    rw [mulBits16,addCarry_value,decode_cons,ih,decode_cons]
    cases x <;> simp only [bitValue,Bool.false_eq_true,ite_false,ite_true,decode_nil,Nat.zero_add,Nat.add_zero]
    all_goals ring

theorem mulBits_length16 (a b : List Bool) : (mulBits16 a b).length ≤ 2*a.length+b.length := by
  induction a with
  | nil => simp [mulBits16]
  | cons x xs ih =>
    have h := addCarry_length (if x then b else []) (false::mulBits16 xs b) false
    change (addCarry (if x then b else []) (false::mulBits16 xs b) false).length ≤ _
    cases x <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.length_nil,List.length_cons] at h ⊢ <;> omega

-- The reference branch is a mathematical specification. Its operational
-- realization below invokes the explicit bit comparison routine 404.
def divCoreBits16 : List Bool → List Bool → List Bool×List Bool
  | [],_ => ([],[])
  | x::xs,b =>
    let qr := divCoreBits16 xs b
    let next := x::qr.2
    if decode b ≤ decode next then (true::qr.1,subBits next b)
    else (false::qr.1,next)

def divModBits16 (a b : List Bool) : List Bool×List Bool :=
  if decode b=0 then ([],a) else divCoreBits16 a b

theorem divCore_length16 (a b : List Bool) :
    (divCoreBits16 a b).1.length=a.length ∧
      (divCoreBits16 a b).2.length ≤ a.length+b.length := by
  induction a with
  | nil => simp [divCoreBits16]
  | cons x xs ih =>
    have hs := subBits_length (x::(divCoreBits16 xs b).2) b
    simp only [List.length_cons] at hs
    have stepEq : divCoreBits16 (x::xs) b =
        if decode b ≤ decode (x::(divCoreBits16 xs b).2)
        then (true::(divCoreBits16 xs b).1,subBits (x::(divCoreBits16 xs b).2) b)
        else (false::(divCoreBits16 xs b).1,x::(divCoreBits16 xs b).2) := rfl
    rw [stepEq]
    split <;> simp only [List.length_cons,Prod.fst,Prod.snd] <;> omega

theorem divCore_invariant16 (a b : List Bool) (hb : 0 < decode b) :
    decode a=decode (divCoreBits16 a b).2+decode b*decode (divCoreBits16 a b).1 ∧
      decode (divCoreBits16 a b).2 < decode b := by
  induction a with
  | nil => simp [divCoreBits16,decode_nil,hb]
  | cons x xs ih =>
    let qr := divCoreBits16 xs b
    have hi : decode xs=decode qr.2+decode b*decode qr.1 ∧ decode qr.2 < decode b := ih
    have hx : bitValue x ≤ 1 := by cases x <;> decide
    have hn : decode (x::qr.2) < 2*decode b := by rw [decode_cons]; omega
    have stepEq : divCoreBits16 (x::xs) b =
        if decode b ≤ decode (x::qr.2) then (true::qr.1,subBits (x::qr.2) b)
        else (false::qr.1,x::qr.2) := rfl
    rw [stepEq]
    by_cases h : decode b ≤ decode (x::qr.2)
    · simp only [if_pos h]
      simp only [subBits_value,decode_cons,show bitValue true=1 from rfl]
      rw [decode_cons] at h hn
      constructor
      · have sub : bitValue x+2*decode qr.2-decode b+decode b=bitValue x+2*decode qr.2 := Nat.sub_add_cancel h
        nlinarith [hi.1]
      · omega
    · simp only [if_neg h]
      simp only [decode_cons,show bitValue false=0 from rfl,Nat.zero_add]
      constructor
      · nlinarith [hi.1]
      · have hl : decode (x::qr.2) < decode b := by omega
        simpa only [decode_cons] using hl

theorem divMod_zero16 (a b : List Bool) (hb : decode b=0) : divModBits16 a b=([],a) := by
  simp [divModBits16,hb]

theorem divMod_value16 (a b : List Bool) :
    decode (divModBits16 a b).1=decode a/decode b ∧
      decode (divModBits16 a b).2=decode a%decode b := by
  by_cases hb : decode b=0
  · simp [divModBits16,hb,decode_nil]
  · have hi := divCore_invariant16 a b (by omega)
    simp only [divModBits16,hb,ite_false]
    have hh := (Nat.div_mod_unique (by omega : 0 < decode b)).2 ⟨hi.1.symm,hi.2⟩
    exact ⟨hh.1.symm,hh.2.symm⟩

theorem divMod_length16 (a b : List Bool) :
    (divModBits16 a b).1.length ≤ a.length ∧
      (divModBits16 a b).2.length ≤ a.length+b.length := by
  unfold divModBits16
  split
  · simp
  · have h := divCore_length16 a b; omega

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryMultiplyProgram16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14
set_option maxHeartbeats 1500000

def mulBudget16 (p : Program) (a b : Nat) : Nat :=
  (3*p.length+300)*(a+1)*(2*a+2*b+5)

theorem mul_execution16 (p : Program)
    (h400 : lookup p 400=some addCarryBody) (h450 : lookup p 450=some mulBody16)
    (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] mulBody16 (wordVal (mulBits16 a b)) t ∧
      t ≤ mulBudget16 p a.length b.length := by
  induction a with
  | nil =>
    have ev := Eval.ite_pos (no := Expr.letE (.call 450 [.snd (.var 0),.var 1])
      (.ite (.fst (.var 1)) (.call 400 [.var 2,.pair (.lit 0) (.var 0),.lit 0])
        (.call 400 [.nil,.pair (.lit 0) (.var 0),.lit 0])))
      (by decide : (1 : Nat)≠0)
      (Eval.isnil_nil (Eval.var (p := p) (rfl : ([wordVal [],wordVal b] : List Value)[0]?=some .nil)))
      (Eval.nil [wordVal [],wordVal b])
    refine ⟨_,ev,?_⟩
    simp only [Nat.size_one,List.length_nil]
    unfold mulBudget16
    simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    nlinarith
  | cons x xs ih =>
    obtain ⟨tr,er,br⟩ := ih
    let m := mulBits16 xs b
    let env := [wordVal (x::xs),wordVal b]
    let nextEnv := wordVal m::env
    have recArgs : Evals p env [.snd (.var 0),.var 1] [wordVal xs,wordVal b] 7 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil env))
    have recurse := Eval.call recArgs h450 er
    obtain ⟨ta,ea,ba⟩ := addCarry_execution p h400 (if x then b else []) (false::m) false
    have arg : Eval p nextEnv (if x then .var 2 else .nil)
        (wordVal (if x then b else [])) (if x then 3 else 1) := by
      cases x with
      | false => exact Eval.nil nextEnv
      | true => exact Eval.var rfl
    have shift : Eval p nextEnv (.pair (.lit 0) (.var 0)) (wordVal (false::m)) 3 := by
      simpa only [wordVal_cons,boolVal,Nat.size_zero] using
        Eval.pair (Eval.lit (p := p) nextEnv 0) (Eval.var (p := p) (i := 0) (env := nextEnv) rfl)
    have carry : Eval p nextEnv (.lit 0) (boolVal false) 1 := by
      simpa only [boolVal,Nat.size_zero] using Eval.lit (p := p) nextEnv 0
    have addArgs := Evals.cons arg (Evals.cons shift (Evals.cons carry (Evals.nil nextEnv)))
    have callAdd := Eval.call addArgs h400 ea
    have bit : Eval p nextEnv (.fst (.var 1)) (boolVal x) 3 := Eval.fst (Eval.var rfl)
    have branch : Eval p nextEnv
        (if x then .call 400 [.var 2,.pair (.lit 0) (.var 0),.lit 0]
         else .call 400 [.nil,.pair (.lit 0) (.var 0),.lit 0])
        (wordVal (mulBits16 (x::xs) b)) ((if x then 3 else 1)+8+ta+p.length+1) := by
      cases x <;> exact callAdd
    have chosen := ite_bool_execution bit branch
    have full := Eval.ite_zero (yes := .nil) (Eval.isnil_pair (Eval.var (p := p) (i := 0) (env := env) rfl))
      (Eval.letE recurse chosen)
    refine ⟨_,full,?_⟩
    have hm := mulBits_length16 xs b
    have alen : (if x then b else []).length+(false::m).length+1 ≤ 2*xs.length+2*b.length+2 := by
      dsimp only [m]
      cases x <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.length_nil,List.length_cons] <;> omega
    have paid := ba.trans (Nat.mul_le_mul_left (p.length+200) alen)
    simp only [List.length_cons]
    unfold mulBudget16 at br ⊢
    split <;> nlinarith

theorem mul_evalOp_execution16 (p : Program)
    (h400 : lookup p 400=some addCarryBody) (h450 : lookup p 450=some mulBody16)
    (a b : Nat) :
    ∃ result t, Eval p [wordVal a.bits,wordVal b.bits] mulBody16 (wordVal result) t ∧
      decode result=SIM14.evalOp .mul a b ∧
      t ≤ mulBudget16 p a.size b.size ∧ result.length ≤ 2*a.size+b.size := by
  obtain ⟨t,run,bound⟩ := mul_execution16 p h400 h450 a.bits b.bits
  refine ⟨mulBits16 a.bits b.bits,t,run,?_,?_,?_⟩
  · simpa only [mulBits_value16,decode_bits,SIM14.evalOp]
  · simpa only [Nat.size_eq_bits_len] using bound
  · simpa only [Nat.size_eq_bits_len] using mulBits_length16 a.bits b.bits

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryDivisionProgram16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14
set_option maxHeartbeats 2000000

def qrVal16 (qr : List Bool×List Bool) : Value := .pair (wordVal qr.1) (wordVal qr.2)
def divCoreBudget16 (p : Program) (a b : Nat) : Nat := (7*p.length+2000)*(a+1)*(2*a+2*b+5)
def divModBudget16 (p : Program) (a b : Nat) : Nat :=
  divCoreBudget16 p a b+2*(p.length+250)*(b+1)+2*p.length+30

private theorem flag_decide16 (flag : Bool) (q : Prop) [Decidable q] (h : flag=true ↔ q) :
    flag=decide q := by
  cases flag with
  | false =>
    have hn : ¬q := by simpa only [Bool.false_eq_true,false_iff] using h
    simp [hn]
  | true =>
    have hy : q := h.mp rfl
    simp [hy]

theorem divCore_execution16 (p : Program)
    (h401 : lookup p 401=some subBody) (h402 : lookup p 402=some compareBody)
    (h404 : lookup p 404=some leBody) (h407 : lookup p 407=some subtractRawBody)
    (h451 : lookup p 451=some divCoreBody16) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] divCoreBody16 (qrVal16 (divCoreBits16 a b)) t ∧
      t ≤ divCoreBudget16 p a.length b.length := by
  induction a with
  | nil =>
    have ev := Eval.ite_pos (no := Expr.letE (.call 451 [.snd (.var 0),.var 1])
      (.letE (.pair (.fst (.var 1)) (.snd (.var 0)))
        (.letE (.call 404 [.var 3,.var 0])
          (.ite (.var 0) (.pair (.pair (.lit 1) (.fst (.var 2))) (.call 401 [.var 1,.var 4]))
            (.pair (.pair (.lit 0) (.fst (.var 2))) (.var 1))))))
      (by decide : (1 : Nat)≠0)
      (Eval.isnil_nil (Eval.var (p := p) (rfl : ([wordVal [],wordVal b] : List Value)[0]?=some .nil)))
      (Eval.pair (Eval.nil [wordVal [],wordVal b]) (Eval.nil [wordVal [],wordVal b]))
    refine ⟨_,ev,?_⟩
    simp only [Nat.size_one,List.length_nil]
    unfold divCoreBudget16
    simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    nlinarith
  | cons x xs ih =>
    obtain ⟨tr,er,br⟩ := ih
    let qr := divCoreBits16 xs b
    let next := x::qr.2
    let env := [wordVal (x::xs),wordVal b]
    let env1 := qrVal16 qr::env
    let env2 := wordVal next::env1
    let env3 := boolVal (decide (decode b ≤ decode next))::env2
    have recArgs : Evals p env [.snd (.var 0),.var 1] [wordVal xs,wordVal b] 7 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil env))
    have recurse := Eval.call recArgs h451 er
    have nextEval : Eval p env1 (.pair (.fst (.var 1)) (.snd (.var 0))) (wordVal next) 6 :=
      Eval.pair (Eval.fst (Eval.var (p := p) (i := 1) (env := env1) rfl))
        (Eval.snd (Eval.var (p := p) (i := 0) (env := env1) rfl))
    obtain ⟨tl,el,bl⟩ := le_execution p h402 b next
    have flagEq := flag_decide16 (leFlag b next) (decode b ≤ decode next) (leFlag_spec b next)
    rw [flagEq] at el
    have leArgs : Evals p env2 [.var 3,.var 0] [wordVal b,wordVal next] 8 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env2))
    have compare := Eval.call leArgs h404 el
    have flag : Eval p env3 (.var 0) (boolVal (decide (decode b ≤ decode next))) 1 := Eval.var rfl
    have lengths := divCore_length16 xs b
    have len : b.length+next.length+1 ≤ xs.length+2*b.length+2 := by
      dsimp only [next,qr]
      simp only [List.length_cons]
      omega
    have payL := bl.trans (Nat.mul_le_mul_left (2*(p.length+250)) len)
    by_cases h : decode b ≤ decode next
    · obtain ⟨ts,es,bs⟩ := sub_execution p h407 next b
      have subArgs : Evals p env3 [.var 1,.var 4] [wordVal next,wordVal b] 10 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env3))
      have subtract := Eval.call subArgs h401 es
      have head : Eval p env3 (.pair (.lit 1) (.fst (.var 2))) (wordVal (true::qr.1)) 7 := by
        simpa only [wordVal_cons,boolVal,Nat.size_one] using
          Eval.pair (Eval.lit (p := p) env3 1) (Eval.fst (Eval.var (p := p) (i := 2) (env := env3) rfl))
      have chosen := Eval.ite_pos (no := Expr.pair (.pair (.lit 0) (.fst (.var 2))) (.var 1))
        (by decide : (1 : Nat)≠0) (by simpa only [h,decide_true,boolVal] using flag)
        (Eval.pair head subtract)
      have full := Eval.ite_zero (yes := .pair .nil .nil)
        (Eval.isnil_pair (Eval.var (p := p) (i := 0) (env := env) rfl))
        (Eval.letE recurse (Eval.letE nextEval (Eval.letE compare chosen)))
      have value : divCoreBits16 (x::xs) b=(true::qr.1,subBits next b) := by
        change (if decode b ≤ decode next then (true::qr.1,subBits next b) else (false::qr.1,next))=(true::qr.1,subBits next b)
        rw [if_pos h]
      refine ⟨tr+tl+ts+3*p.length+51,?_,?_⟩
      · convert full using 1 <;> (try simp only [divCoreBody16,value,qrVal16,Nat.size_one]) <;> ring
      · have len' : next.length+b.length+1 ≤ xs.length+2*b.length+2 := by omega
        have payS := bs.trans (Nat.mul_le_mul_left (2*(p.length+300)) len')
        simp only [Nat.size_one,List.length_cons]
        unfold divCoreBudget16 at br ⊢
        nlinarith
    · have head : Eval p env3 (.pair (.lit 0) (.fst (.var 2))) (wordVal (false::qr.1)) 6 := by
        simpa only [wordVal_cons,boolVal,Nat.size_zero] using
          Eval.pair (Eval.lit (p := p) env3 0) (Eval.fst (Eval.var (p := p) (i := 2) (env := env3) rfl))
      have last : Eval p env3 (.var 1) (wordVal next) 2 := Eval.var rfl
      have chosen := Eval.ite_zero (yes := Expr.pair (.pair (.lit 1) (.fst (.var 2))) (.call 401 [.var 1,.var 4]))
        (by simpa only [h,decide_false,boolVal] using flag) (Eval.pair head last)
      have full := Eval.ite_zero (yes := .pair .nil .nil)
        (Eval.isnil_pair (Eval.var (p := p) (i := 0) (env := env) rfl))
        (Eval.letE recurse (Eval.letE nextEval (Eval.letE compare chosen)))
      have value : divCoreBits16 (x::xs) b=(false::qr.1,next) := by
        change (if decode b ≤ decode next then (true::qr.1,subBits next b) else (false::qr.1,next))=(false::qr.1,next)
        rw [if_neg h]
      refine ⟨tr+tl+2*p.length+40,?_,?_⟩
      · convert full using 1 <;> (try simp only [divCoreBody16,value,qrVal16]) <;> ring
      · simp only [List.length_cons]
        unfold divCoreBudget16 at br ⊢
        nlinarith

theorem divMod_execution16 (p : Program)
    (h401 : lookup p 401=some subBody) (h402 : lookup p 402=some compareBody)
    (h403 : lookup p 403=some eqBody) (h404 : lookup p 404=some leBody)
    (h407 : lookup p 407=some subtractRawBody) (h451 : lookup p 451=some divCoreBody16)
    (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] divModBody16 (qrVal16 (divModBits16 a b)) t ∧
      t≤divModBudget16 p a.length b.length := by
  obtain ⟨te,ee,be⟩ := eq_execution p h402 b []
  have ff := flag_decide16 (compareBits b []).2 (decode b=0)
    (by simpa only [decode_nil] using (compareBits_spec b []).2)
  rw [ff] at ee
  let env := [wordVal a,wordVal b]
  let env1 := boolVal (decide (decode b=0))::env
  have argv : Evals p env [.var 1,.nil] [wordVal b,.nil] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.nil env) (Evals.nil env))
  have test := Eval.call argv h403 ee
  have flag : Eval p env1 (.var 0) (boolVal (decide (decode b=0))) 1 := Eval.var rfl
  by_cases h : decode b=0
  · have last : Eval p env1 (.pair .nil (.var 1)) (qrVal16 ([],a)) 4 :=
      Eval.pair (Eval.nil env1) (Eval.var (p := p) (i := 1) (env := env1) rfl)
    have chosen := Eval.ite_pos (no := Expr.call 451 [.var 1,.var 2])
      (by decide : (1 : Nat)≠0) (by simpa only [h,decide_true,boolVal] using flag) last
    refine ⟨te+p.length+15,?_,?_⟩
    · convert Eval.letE test chosen using 1 <;> (try simp only [divModBody16,divModBits16,h,ite_true,Nat.size_one]) <;> ring
    · unfold divModBudget16
      simp only [List.length_nil,Nat.add_zero,Nat.size_one] at be ⊢
      omega
  · obtain ⟨tc,ec,bc⟩ := divCore_execution16 p h401 h402 h404 h407 h451 a b
    have args : Evals p env1 [.var 1,.var 2] [wordVal a,wordVal b] 8 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil env1))
    have call := Eval.call args h451 ec
    have chosen := Eval.ite_zero (yes := Expr.pair .nil (.var 1))
      (by simpa only [h,decide_false,boolVal] using flag) call
    refine ⟨te+tc+2*p.length+19,?_,?_⟩
    · convert Eval.letE test chosen using 1 <;> (try simp only [divModBody16,divModBits16,h,ite_false]) <;> ring
    · unfold divModBudget16
      simp only [List.length_nil,Nat.add_zero] at be
      omega

theorem div_execution16 (p : Program)
    (h401 : lookup p 401=some subBody) (h402 : lookup p 402=some compareBody)
    (h403 : lookup p 403=some eqBody) (h404 : lookup p 404=some leBody)
    (h407 : lookup p 407=some subtractRawBody) (h451 : lookup p 451=some divCoreBody16)
    (h452 : lookup p 452=some divModBody16) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] divBody16 (wordVal (divModBits16 a b).1) t ∧
      t≤divModBudget16 p a.length b.length+p.length+8 := by
  obtain ⟨t,et,bt⟩ := divMod_execution16 p h401 h402 h403 h404 h407 h451 a b
  have args : Evals p [wordVal a,wordVal b] [.var 0,.var 1] [wordVal a,wordVal b] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  exact ⟨_,Eval.fst (Eval.call args h452 et),by omega⟩

theorem mod_execution16 (p : Program)
    (h401 : lookup p 401=some subBody) (h402 : lookup p 402=some compareBody)
    (h403 : lookup p 403=some eqBody) (h404 : lookup p 404=some leBody)
    (h407 : lookup p 407=some subtractRawBody) (h451 : lookup p 451=some divCoreBody16)
    (h452 : lookup p 452=some divModBody16) (a b : List Bool) :
    ∃ t, Eval p [wordVal a,wordVal b] modBody16 (wordVal (divModBits16 a b).2) t ∧
      t≤divModBudget16 p a.length b.length+p.length+8 := by
  obtain ⟨t,et,bt⟩ := divMod_execution16 p h401 h402 h403 h404 h407 h451 a b
  have args : Evals p [wordVal a,wordVal b] [.var 0,.var 1] [wordVal a,wordVal b] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  exact ⟨_,Eval.snd (Eval.call args h452 et),by omega⟩

theorem div_evalOp_execution16 (p : Program)
    (h401 : lookup p 401=some subBody) (h402 : lookup p 402=some compareBody)
    (h403 : lookup p 403=some eqBody) (h404 : lookup p 404=some leBody)
    (h407 : lookup p 407=some subtractRawBody) (h451 : lookup p 451=some divCoreBody16)
    (h452 : lookup p 452=some divModBody16) (a b : Nat) :
    ∃ result t, Eval p [wordVal a.bits,wordVal b.bits] divBody16 (wordVal result) t ∧
      decode result=SIM14.evalOp .div a b ∧
      t≤divModBudget16 p a.size b.size+p.length+8 ∧ result.length≤a.size := by
  obtain ⟨t,et,bt⟩ := div_execution16 p h401 h402 h403 h404 h407 h451 h452 a.bits b.bits
  refine ⟨(divModBits16 a.bits b.bits).1,t,et,?_,?_,?_⟩
  · simpa only [decode_bits,SIM14.evalOp] using (divMod_value16 a.bits b.bits).1
  · simpa only [Nat.size_eq_bits_len] using bt
  · simpa only [Nat.size_eq_bits_len] using (divMod_length16 a.bits b.bits).1

theorem mod_evalOp_execution16 (p : Program)
    (h401 : lookup p 401=some subBody) (h402 : lookup p 402=some compareBody)
    (h403 : lookup p 403=some eqBody) (h404 : lookup p 404=some leBody)
    (h407 : lookup p 407=some subtractRawBody) (h451 : lookup p 451=some divCoreBody16)
    (h452 : lookup p 452=some divModBody16) (a b : Nat) :
    ∃ result t, Eval p [wordVal a.bits,wordVal b.bits] modBody16 (wordVal result) t ∧
      decode result=SIM14.evalOp .mod a b ∧
      t≤divModBudget16 p a.size b.size+p.length+8 ∧ result.length≤a.size+b.size := by
  obtain ⟨t,et,bt⟩ := mod_execution16 p h401 h402 h403 h404 h407 h451 h452 a.bits b.bits
  refine ⟨(divModBits16 a.bits b.bits).2,t,et,?_,?_,?_⟩
  · simpa only [decode_bits,SIM14.evalOp] using (divMod_value16 a.bits b.bits).2
  · simpa only [Nat.size_eq_bits_len] using bt
  · simpa only [Nat.size_eq_bits_len] using (divMod_length16 a.bits b.bits).2

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryNormalize16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14
set_option maxHeartbeats 1200000

def normalizeBits16 : List Bool → List Bool
  | [] => []
  | x::xs => match normalizeBits16 xs with
    | [] => if x then [true] else []
    | y::ys => x::y::ys

theorem normalize_bits16 (xs : List Bool) : normalizeBits16 xs=(decode xs).bits := by
  induction xs with
  | nil => simp [normalizeBits16,decode_nil]
  | cons x xs ih =>
    change normalizeBits16 (x::xs)=(Nat.bit x (decode xs)).bits
    by_cases hz : decode xs=0
    · have tail : normalizeBits16 xs=[] := by simpa only [hz,Nat.zero_bits] using ih
      cases x <;> simp [normalizeBits16,tail,hz,Nat.bit]
    · have nonempty : (decode xs).bits≠[] := by
        intro h
        have hd := congrArg decode h
        simp only [decode_bits,decode_nil] at hd
        exact hz hd
      have value := (Nat.bits_append_bit (decode xs) x (by intro he; exact False.elim (hz he))).symm
      cases ht : (decode xs).bits with
      | nil => exact False.elim (nonempty ht)
      | cons y ys => simpa only [normalizeBits16,ih,ht] using value

theorem normalize_value16 (xs : List Bool) : decode (normalizeBits16 xs)=decode xs := by
  rw [normalize_bits16,decode_bits]

theorem normalize_length16 (xs : List Bool) :
    (normalizeBits16 xs).length=(decode xs).size ∧ (normalizeBits16 xs).length≤xs.length := by
  rw [normalize_bits16]
  simp only [Nat.size_eq_bits_len]
  exact ⟨True.intro,by simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr (decode_lt_power xs)⟩

def normalizeBody16 : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.letE (.call 455 [.snd (.var 0)])
      (.ite (.isnil (.var 0))
        (.ite (.fst (.var 1)) (.pair (.lit 1) .nil) .nil)
        (.pair (.fst (.var 1)) (.var 0))))

theorem normalize_no_scalar16 : noScalar normalizeBody16=true := by decide

theorem normalize_execution16 (p : Program) (hp : lookup p 455=some normalizeBody16) (xs : List Bool) :
    ∃ t, Eval p [wordVal xs] normalizeBody16 (wordVal (normalizeBits16 xs)) t ∧
      t≤(p.length+30)*(xs.length+1) := by
  induction xs with
  | nil =>
    have ev := Eval.ite_pos (no := Expr.letE (.call 455 [.snd (.var 0)])
      (.ite (.isnil (.var 0)) (.ite (.fst (.var 1)) (.pair (.lit 1) .nil) .nil)
        (.pair (.fst (.var 1)) (.var 0)))) (by decide : (1 : Nat)≠0)
      (Eval.isnil_nil (Eval.var (p := p) (rfl : ([wordVal []] : List Value)[0]?=some .nil)))
      (Eval.nil [wordVal []])
    refine ⟨_,ev,?_⟩
    simp only [Nat.size_one,List.length_nil,Nat.zero_add,Nat.mul_one]
    omega
  | cons x xs ih =>
    obtain ⟨t,et,bt⟩ := ih
    let env := [wordVal (x::xs)]
    let env1 := wordVal (normalizeBits16 xs)::env
    have argv : Evals p env [.snd (.var 0)] [wordVal xs] 4 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil env)
    have recurse := Eval.call argv hp et
    have bit : Eval p env1 (.fst (.var 1)) (boolVal x) 3 := Eval.fst (Eval.var rfl)
    cases hn : normalizeBits16 xs with
    | nil =>
      have cond : Eval p env1 (.isnil (.var 0)) (.nat 1) 2 := by
        dsimp only [env1]
        rw [hn]
        exact Eval.isnil_nil (Eval.var rfl)
      cases x with
      | false =>
        have last := Eval.ite_zero (yes := Expr.pair (.lit 1) .nil) bit (Eval.nil (p := p) env1)
        have middle := Eval.ite_pos (no := Expr.pair (.fst (.var 1)) (.var 0)) (by decide : (1 : Nat)≠0) cond last
        have full := Eval.ite_zero (yes := .nil) (Eval.isnil_pair (Eval.var (p := p) (i := 0) (env := env) rfl)) (Eval.letE recurse middle)
        refine ⟨t+p.length+18,?_,?_⟩
        · convert full using 1 <;> (try simp only [normalizeBody16,normalizeBits16,hn,Nat.size_one,Bool.false_eq_true,ite_false,wordVal_nil]) <;> ring
        · simp only [Nat.size_one,List.length_cons,Nat.mul_add,Nat.mul_one] at bt ⊢; omega
      | true =>
        have pair : Eval p env1 (.pair (.lit 1) .nil) (wordVal [true]) 4 := by
          simpa only [wordVal_cons,wordVal_nil,boolVal,Nat.size_one] using Eval.pair (Eval.lit (p := p) env1 1) (Eval.nil env1)
        have last := Eval.ite_pos (no := Expr.nil) (by decide : (1 : Nat)≠0) bit pair
        have middle := Eval.ite_pos (no := Expr.pair (.fst (.var 1)) (.var 0)) (by decide : (1 : Nat)≠0) cond last
        have full := Eval.ite_zero (yes := .nil) (Eval.isnil_pair (Eval.var (p := p) (i := 0) (env := env) rfl)) (Eval.letE recurse middle)
        refine ⟨t+p.length+22,?_,?_⟩
        · convert full using 1 <;> (try simp only [normalizeBody16,normalizeBits16,hn,Nat.size_one,ite_true]) <;> ring
        · simp only [Nat.size_one,List.length_cons,Nat.mul_add,Nat.mul_one] at bt ⊢; omega
    | cons y ys =>
      have cond : Eval p env1 (.isnil (.var 0)) (.nat 0) 2 := by
        dsimp only [env1]
        rw [hn]
        exact Eval.isnil_pair (Eval.var rfl)
      have tail : Eval p env1 (.var 0) (wordVal (y::ys)) 1 := by
        dsimp only [env1]
        rw [hn]
        exact Eval.var rfl
      have pair := Eval.pair bit tail
      have middle := Eval.ite_zero (yes := Expr.ite (.fst (.var 1)) (.pair (.lit 1) .nil) .nil) cond pair
      have full := Eval.ite_zero (yes := .nil) (Eval.isnil_pair (Eval.var (p := p) (i := 0) (env := env) rfl)) (Eval.letE recurse middle)
      refine ⟨t+p.length+17,?_,?_⟩
      · convert full using 1 <;> (try simp only [normalizeBody16,normalizeBits16,hn,wordVal_cons]) <;> ring
      · simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at bt ⊢; omega

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryProductCosts16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14

private theorem move_four16 (c L x : Nat) : c*L*(4*x)=(4*c)*L*x := by ring

theorem mulBudget_polynomial16 (p : Program) (a b : Nat) :
    mulBudget16 p a b ≤ 1000*(p.length+1)*(a+b+2)^2 := by
  unfold mulBudget16
  ring_nf
  omega

theorem divBudget_polynomial16 (p : Program) (a b : Nat) :
    divModBudget16 p a b+p.length+8 ≤ 10000*(p.length+1)*(a+b+2)^2 := by
  unfold divModBudget16 divCoreBudget16
  ring_nf
  omega

private theorem square_le_cube16 (n : Nat) (hn : 1 ≤ n) : (n+1)^2 ≤ 4*n^3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

theorem scalar_tariff_dominates_square16 (op : BinOp) (a b : Nat) :
    (a.size+b.size+2)^2 ≤ 4*scalarCost op a b := by
  have square := square_le_cube16 (a.size+b.size+1) (by omega)
  have bigger : (a.size+b.size+1)^3 ≤ (a.size+b.size+(evalOp op a b).size+1)^3 :=
    Nat.pow_le_pow_left (by omega) 3
  have paid : (a.size+b.size+1)^3 ≤ scalarCost op a b := by unfold scalarCost; omega
  exact square.trans (Nat.mul_le_mul_left 4 paid)

theorem mulBudget_tariff16 (p : Program) (a b : Nat) :
    mulBudget16 p a.size b.size ≤ 4000*(p.length+1)*scalarCost .mul a b := by
  have h := (mulBudget_polynomial16 p a.size b.size).trans
    (Nat.mul_le_mul_left (1000*(p.length+1)) (scalar_tariff_dominates_square16 .mul a b))
  rw [move_four16] at h
  exact h

theorem divBudget_tariff16 (p : Program) (a b : Nat) :
    divModBudget16 p a.size b.size+p.length+8 ≤ 40000*(p.length+1)*scalarCost .div a b := by
  have h := (divBudget_polynomial16 p a.size b.size).trans
    (Nat.mul_le_mul_left (10000*(p.length+1)) (scalar_tariff_dominates_square16 .div a b))
  rw [move_four16] at h
  exact h

theorem modBudget_tariff16 (p : Program) (a b : Nat) :
    divModBudget16 p a.size b.size+p.length+8 ≤ 40000*(p.length+1)*scalarCost .mod a b := by
  have h := (divBudget_polynomial16 p a.size b.size).trans
    (Nat.mul_le_mul_left (10000*(p.length+1)) (scalar_tariff_dominates_square16 .mod a b))
  rw [move_four16] at h
  exact h

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryScalar16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14
set_option maxHeartbeats 2000000

def rawLabel : BinOp → Nat
  | .eq => 408 | .le => 409 | .lt => 410 | .add => 411
  | .sub => 401 | .mul => 450 | .div => 453 | .mod => 454
def rawBody : BinOp → Expr
  | .eq => eqWordBody | .le => leWordBody | .lt => ltWordBody | .add => addBody
  | .sub => subBody | .mul => mulBody16 | .div => divBody16 | .mod => modBody16

def scalarExpr (op : BinOp) (a b : Expr) : Expr := .call 455 [.call (rawLabel op) [a,b]]

structure ScalarCode (p : Program) extends BasicCode p : Prop where
  h401 : lookup p 401=some subBody
  h408 : lookup p 408=some eqWordBody
  h409 : lookup p 409=some leWordBody
  h410 : lookup p 410=some ltWordBody
  h411 : lookup p 411=some addBody
  h450 : lookup p 450=some mulBody16
  h451 : lookup p 451=some divCoreBody16
  h452 : lookup p 452=some divModBody16
  h453 : lookup p 453=some divBody16
  h454 : lookup p 454=some modBody16
  h455 : lookup p 455=some normalizeBody16

theorem raw_lookup (p : Program) (code : ScalarCode p) (op : BinOp) :
    lookup p (rawLabel op)=some (rawBody op) := by
  cases op with
  | eq => exact code.h408
  | le => exact code.h409
  | lt => exact code.h410
  | add => exact code.h411
  | sub => exact code.h401
  | mul => exact code.h450
  | div => exact code.h453
  | mod => exact code.h454

theorem basic_budget_tariff (p : Program) (op : BinOp) (a b : Nat) :
    4*(p.length+400)*(a.size+b.size+1) ≤ 40000*(p.length+1)*scalarCost op a b := by
  have sq := scalar_tariff_dominates_square16 op a b
  have one : a.size+b.size+2 ≤ (a.size+b.size+2)^2 := Nat.le_pow (by decide)
  have small : a.size+b.size+1 ≤ 4*scalarCost op a b := by omega
  have paid := Nat.mul_le_mul_left (4*(p.length+400)) small
  have coeff : 4*(p.length+400)*4 ≤ 40000*(p.length+1) := by omega
  exact paid.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (scalarCost op a b) coeff)

theorem raw_scalar_execution (p : Program) (code : ScalarCode p) (op : BinOp) (a b : Nat) :
    ∃ result t, Eval p [wordVal a.bits,wordVal b.bits] (rawBody op) (wordVal result) t ∧
      decode result=evalOp op a b ∧ t ≤ 40000*(p.length+1)*scalarCost op a b ∧
      result.length ≤ 2*(a.size+b.size+2) := by
  cases op with
  | eq =>
    obtain ⟨t,et,bt⟩ := eq_word_execution p code.toBasicCode a.bits b.bits
    refine ⟨[(compareBits a.bits b.bits).2],t,et,?_,?_,by simp only [List.length_cons,List.length_nil]; omega⟩
    · simpa only [decode_bits] using eq_word_value a.bits b.bits
    · have bb : t ≤ 4*(p.length+400)*(a.size+b.size+1) := by simpa only [←Nat.size_eq_bits_len] using bt
      exact bb.trans (basic_budget_tariff p .eq a b)
  | le =>
    obtain ⟨t,et,bt⟩ := le_word_execution p code.toBasicCode a.bits b.bits
    refine ⟨[leFlag a.bits b.bits],t,et,?_,?_,by simp only [List.length_cons,List.length_nil]; omega⟩
    · simpa only [decode_bits] using le_word_value a.bits b.bits
    · have bb : t ≤ 4*(p.length+400)*(a.size+b.size+1) := by simpa only [←Nat.size_eq_bits_len] using bt
      exact bb.trans (basic_budget_tariff p .le a b)
  | lt =>
    obtain ⟨t,et,bt⟩ := lt_word_execution p code.toBasicCode a.bits b.bits
    refine ⟨[(compareBits a.bits b.bits).1],t,et,?_,?_,by simp only [List.length_cons,List.length_nil]; omega⟩
    · simpa only [decode_bits] using lt_word_value a.bits b.bits
    · have bb : t ≤ 4*(p.length+400)*(a.size+b.size+1) := by simpa only [←Nat.size_eq_bits_len] using bt
      exact bb.trans (basic_budget_tariff p .lt a b)
  | add =>
    obtain ⟨t,et,bt⟩ := add_word_execution p code.toBasicCode a.bits b.bits
    refine ⟨addBits a.bits b.bits,t,et,?_,?_,?_⟩
    · simpa only [decode_bits] using add_word_value a.bits b.bits
    · have bb : t ≤ 4*(p.length+400)*(a.size+b.size+1) := by simpa only [←Nat.size_eq_bits_len] using bt
      exact bb.trans (basic_budget_tariff p .add a b)
    · have bound : (addBits a.bits b.bits).length ≤ max a.size b.size+1 := by
        simpa only [addBits,←Nat.size_eq_bits_len] using addCarry_length a.bits b.bits false
      omega
  | sub =>
    obtain ⟨t,et,bt⟩ := sub_word_execution p code.toBasicCode a.bits b.bits
    refine ⟨subBits a.bits b.bits,t,et,?_,?_,?_⟩
    · simpa only [decode_bits] using sub_word_value a.bits b.bits
    · have bb : t ≤ 4*(p.length+400)*(a.size+b.size+1) := by simpa only [←Nat.size_eq_bits_len] using bt
      exact bb.trans (basic_budget_tariff p .sub a b)
    · have bound : (subBits a.bits b.bits).length ≤ max a.size b.size := by
        simpa only [←Nat.size_eq_bits_len] using subBits_length a.bits b.bits
      omega
  | mul =>
    obtain ⟨result,t,et,hv,bt,bl⟩ := mul_evalOp_execution16 p code.h400 code.h450 a b
    exact ⟨result,t,et,hv,bt.trans ((mulBudget_tariff16 p a b).trans (by nlinarith)),by omega⟩
  | div =>
    obtain ⟨result,t,et,hv,bt,bl⟩ := div_evalOp_execution16 p code.h401 code.h402 code.h403 code.h404 code.h407 code.h451 code.h452 a b
    exact ⟨result,t,et,hv,bt.trans (divBudget_tariff16 p a b),by omega⟩
  | mod =>
    obtain ⟨result,t,et,hv,bt,bl⟩ := mod_evalOp_execution16 p code.h401 code.h402 code.h403 code.h404 code.h407 code.h451 code.h452 a b
    exact ⟨result,t,et,hv,bt.trans (modBudget_tariff16 p a b),by omega⟩

theorem scalar_execution {p : Program} (code : ScalarCode p) (op : BinOp)
    (env : List Value) (ae be : Expr) (a b ta tb : Nat)
    (ea : Eval p env ae (wordVal a.bits) ta) (eb : Eval p env be (wordVal b.bits) tb) :
    ∃ t, Eval p env (scalarExpr op ae be) (wordVal (evalOp op a b).bits) t ∧
      t ≤ ta+tb+50000*(p.length+1)*scalarCost op a b := by
  obtain ⟨result,tr,er,hv,br,bl⟩ := raw_scalar_execution p code op a b
  obtain ⟨tn,en,bn⟩ := normalize_execution16 p code.h455 result
  have normalized : normalizeBits16 result=(evalOp op a b).bits := by rw [normalize_bits16,hv]
  have args := Evals.cons ea (Evals.cons eb (Evals.nil env))
  have rawCall := Eval.call args (raw_lookup p code op) er
  have allCall := Eval.call (Evals.cons rawCall (Evals.nil env)) code.h455 en
  refine ⟨ta+tb+tr+tn+2*p.length+7,?_,?_⟩
  · convert allCall using 1 <;> (try simp only [scalarExpr,normalized]) <;> omega
  · have sq := scalar_tariff_dominates_square16 op a b
    have one : a.size+b.size+2 ≤ (a.size+b.size+2)^2 := Nat.le_pow (by decide)
    have positive : 1 ≤ (a.size+b.size+2)^2 := Nat.one_le_pow 2 _ (by omega)
    have small : result.length+1 ≤ 12*scalarCost op a b := by omega
    have npay := bn.trans (Nat.mul_le_mul_left (p.length+30) small)
    have nc : (p.length+30)*12 ≤ 360*(p.length+1) := by omega
    have nbound : tn ≤ 360*(p.length+1)*scalarCost op a b :=
      npay.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (scalarCost op a b) nc)
    have fee : 1 ≤ scalarCost op a b := scalarCost_pos op a b
    have direct : 2*p.length+7 ≤ 9*(p.length+1)*scalarCost op a b := by
      have h := Nat.mul_le_mul_left (9*(p.length+1)) fee
      simp only [Nat.mul_one] at h
      omega
    simp only [Nat.mul_assoc] at br nbound direct ⊢
    omega

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryExpansionDefs16.lean
section
namespace SmallDiameterColoring.SIM16.Expansion
open SIM14 Binary BinaryInput
set_option maxHeartbeats 2000000

def wordExpr : List Bool → Expr
  | [] => .nil
  | x::xs => .pair (bitExpr x) (wordExpr xs)
def natExpr (n : Nat) : Expr := .pair (.lit 0) (wordExpr n.bits)
def zeroExpr (e : Expr) : Expr := .call 403 [.snd e,.nil]
def nilTestExpr (e : Expr) : Expr := .ite (.isnil (.fst e)) (natExpr 1) (natExpr 0)

mutual
def expandExpr : Expr → Expr
  | .var i => .var i
  | .lit n => natExpr n
  | .nil => .pair .nil .nil
  | .pair a b => .pair (.lit 1) (.pair (expandExpr a) (expandExpr b))
  | .fst a => .fst (.snd (expandExpr a))
  | .snd a => .snd (.snd (expandExpr a))
  | .isnil a => nilTestExpr (expandExpr a)
  | .bin op a b => .pair (.lit 0) (scalarExpr op (.snd (expandExpr a)) (.snd (expandExpr b)))
  | .ite c yes no => .ite (zeroExpr (expandExpr c)) (expandExpr no) (expandExpr yes)
  | .letE a b => .letE (expandExpr a) (expandExpr b)
  | .call label args => .call label (expandExprs args)
def expandExprs : List Expr → List Expr
  | [] => []
  | x::xs => expandExpr x::expandExprs xs
end

def expandProgram (p : Program) : Program := p.map (fun e => (e.1,expandExpr e.2))
def RefinesCode (p q : Program) : Prop :=
  ∀ label body, lookup p label=some body → lookup q label=some (expandExpr body)
def expansionFactor (q : Program) : Nat := 60000*(q.length+1)+1000

theorem word_literal_execution (p : Program) (env : List Value) (xs : List Bool) :
    ∃ t, Eval p env (wordExpr xs) (wordVal xs) t ∧ t ≤ 3*xs.length+1 := by
  induction xs with
  | nil => exact ⟨1,Eval.nil env,by simp⟩
  | cons x xs ih =>
    obtain ⟨t,et,bt⟩ := ih
    obtain ⟨tb,eb,bb⟩ := bit_execution p env x
    exact ⟨_,Eval.pair eb et,by simp only [List.length_cons]; omega⟩

theorem nat_literal_execution (p : Program) (env : List Value) (n : Nat) :
    ∃ t, Eval p env (natExpr n) (binaryTree (.nat n)) t ∧ t ≤ 3*(n.size+1) := by
  obtain ⟨t,et,bt⟩ := word_literal_execution p env n.bits
  have zero : Eval p env (.lit 0) (.nat 0) 1 := by simpa only [Nat.size_zero] using Eval.lit (p := p) env 0
  exact ⟨_,Eval.pair zero et,by rw [Nat.size_eq_bits_len] at bt; omega⟩

theorem nil_test_execution (p : Program) (env : List Value) (e : Expr) (v : Value) (t : Nat)
    (he : Eval p env e (binaryTree v) t) :
    ∃ u, Eval p env (nilTestExpr e)
      (binaryTree (match v with | .nil => .nat 1 | _ => .nat 0)) u ∧ u ≤ t+10 := by
  obtain ⟨t0,e0,b0⟩ := nat_literal_execution p env 0
  obtain ⟨t1,e1,b1⟩ := nat_literal_execution p env 1
  simp only [Nat.size_zero,Nat.size_one] at b0 b1
  cases v with
  | nil =>
    have test := Eval.isnil_nil (Eval.fst he)
    exact ⟨_,Eval.ite_pos (by decide : (1 : Nat)≠0) test e1,by simp only [Nat.size_one]; omega⟩
  | nat n =>
    have test := Eval.isnil_nat (Eval.fst he)
    exact ⟨_,Eval.ite_zero test e0,by omega⟩
  | pair a b =>
    have test := Eval.isnil_nat (Eval.fst he)
    exact ⟨_,Eval.ite_zero test e0,by omega⟩

theorem zero_flag (n : Nat) : (compareBits n.bits []).2=decide (n=0) := by
  have h : (compareBits n.bits []).2=true ↔ n=0 := by
    simpa only [decode_bits,decode_nil] using (compareBits_spec n.bits []).2
  cases hf : (compareBits n.bits []).2 <;> by_cases hn : n=0 <;> simp_all

theorem zero_test_execution (p : Program) (code : ScalarCode p)
    (env : List Value) (e : Expr) (n t : Nat) (he : Eval p env e (binaryTree (.nat n)) t) :
    ∃ u, Eval p env (zeroExpr e) (boolVal (decide (n=0))) u ∧
      u ≤ t+3*(p.length+300)*(n.size+1) := by
  obtain ⟨tr,er,br⟩ := eq_execution p code.h402 n.bits []
  have args := Evals.cons (Eval.snd he) (Evals.cons (Eval.nil env) (Evals.nil env))
  have call := Eval.call args code.h403 er
  refine ⟨t+tr+p.length+6,?_,?_⟩
  · convert call using 1 <;> (try simp only [zeroExpr,zero_flag]) <;> omega
  · rw [Nat.size_eq_bits_len] at br
    simp only [List.length_nil,Nat.add_zero] at br
    nlinarith

theorem expansion_factor_bounds (q : Program) :
    1 ≤ expansionFactor q ∧ 10 ≤ expansionFactor q ∧
      q.length+1 ≤ expansionFactor q ∧
      3*(q.length+300)+2 ≤ expansionFactor q ∧
      50000*(q.length+1)+4 ≤ expansionFactor q := by unfold expansionFactor; omega

end SmallDiameterColoring.SIM16.Expansion
end

-- Archival module: BinaryExpansion16.lean
section
namespace SmallDiameterColoring.SIM16.Expansion
open SIM14 Binary BinaryInput
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

mutual
theorem expand_eval {p q : Program} (codes : RefinesCode p q) (scalars : ScalarCode q)
    {env : List Value} {e : Expr} {v : Value} {t : Nat} (ev : Eval p env e v t) :
    ∃ u, Eval q (env.map binaryTree) (expandExpr e) (binaryTree v) u ∧ u ≤ expansionFactor q*t := by
  obtain ⟨hC,h10,hp,hcond,hscalar⟩ := expansion_factor_bounds q
  cases ev with
  | @var env i v hv =>
    have mapped : (env.map binaryTree)[i]?=some (binaryTree v) := by
      rw [List.getElem?_map,hv]; rfl
    exact ⟨i+1,Eval.var mapped,by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (i+1) hC⟩
  | lit env n =>
    obtain ⟨u,eu,bu⟩ := nat_literal_execution q (env.map binaryTree) n
    exact ⟨u,eu,bu.trans (Nat.mul_le_mul_right (n.size+1) (by omega))⟩
  | nil env =>
    exact ⟨3,Eval.pair (Eval.nil _) (Eval.nil _),by simpa only [Nat.mul_one] using (show 3 ≤ expansionFactor q by omega)⟩
  | pair ha hb =>
    obtain ⟨ua,ea,ba⟩ := expand_eval codes scalars ha
    obtain ⟨ub,eb,bb⟩ := expand_eval codes scalars hb
    have one : Eval q (env.map binaryTree) (.lit 1) (.nat 1) 2 := by simpa only [Nat.size_one] using Eval.lit (p := q) (env.map binaryTree) 1
    exact ⟨_,Eval.pair one (Eval.pair ea eb),by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | fst he =>
    obtain ⟨u,eu,bu⟩ := expand_eval codes scalars he
    exact ⟨_,Eval.fst (Eval.snd eu),by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | snd he =>
    obtain ⟨u,eu,bu⟩ := expand_eval codes scalars he
    exact ⟨_,Eval.snd (Eval.snd eu),by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | isnil_nil he =>
    obtain ⟨u,eu,bu⟩ := expand_eval codes scalars he
    obtain ⟨w,ew,bw⟩ := nil_test_execution q (env.map binaryTree) _ .nil u eu
    exact ⟨w,ew,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | isnil_nat he =>
    obtain ⟨u,eu,bu⟩ := expand_eval codes scalars he
    obtain ⟨w,ew,bw⟩ := nil_test_execution q (env.map binaryTree) _ (.nat _) u eu
    exact ⟨w,ew,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | isnil_pair he =>
    obtain ⟨u,eu,bu⟩ := expand_eval codes scalars he
    obtain ⟨w,ew,bw⟩ := nil_test_execution q (env.map binaryTree) _ (.pair _ _) u eu
    exact ⟨w,ew,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | @bin env a b x y ta tb op ha hb =>
    obtain ⟨ua,ea,ba⟩ := expand_eval codes scalars ha
    obtain ⟨ub,eb,bb⟩ := expand_eval codes scalars hb
    obtain ⟨us,es,bs⟩ := scalar_execution scalars op (env.map binaryTree)
      (.snd (expandExpr a)) (.snd (expandExpr b)) x y (ua+1) (ub+1) (Eval.snd ea) (Eval.snd eb)
    have zero : Eval q (env.map binaryTree) (.lit 0) (.nat 0) 1 := by simpa only [Nat.size_zero] using Eval.lit (p := q) (env.map binaryTree) 0
    refine ⟨_,Eval.pair zero es,?_⟩
    have fee : 1 ≤ scalarCost op x y := scalarCost_pos op x y
    have paid := Nat.mul_le_mul_right (scalarCost op x y) hscalar
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at paid bs ⊢
    omega
  | @ite_zero env c yes no v tc tn hc hn =>
    obtain ⟨uc,ec,bc⟩ := expand_eval codes scalars hc
    obtain ⟨un,en,bn⟩ := expand_eval codes scalars hn
    obtain ⟨ut,et,bt⟩ := zero_test_execution q scalars (env.map binaryTree) _ 0 uc ec
    have test : Eval q (env.map binaryTree) (zeroExpr (expandExpr c)) (.nat 1) ut := by simpa only [decide_true,boolVal] using et
    refine ⟨_,Eval.ite_pos (by decide : (1 : Nat)≠0) test en,?_⟩
    simp only [Nat.size_zero,Nat.zero_add,Nat.mul_one] at bt
    simp only [Nat.size_one,Nat.mul_add,Nat.mul_one]
    omega
  | @ite_pos env c yes no v n tc ty hn hc hy =>
    obtain ⟨uc,ec,bc⟩ := expand_eval codes scalars hc
    obtain ⟨uy,ey,byy⟩ := expand_eval codes scalars hy
    obtain ⟨ut,et,bt⟩ := zero_test_execution q scalars (env.map binaryTree) _ n uc ec
    have test : Eval q (env.map binaryTree) (zeroExpr (expandExpr c)) (.nat 0) ut := by simpa only [decide_eq_false hn,boolVal] using et
    refine ⟨_,Eval.ite_zero test ey,?_⟩
    have paid := Nat.mul_le_mul_right (n.size+1) hcond
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at paid bt ⊢
    omega
  | letE he hb =>
    obtain ⟨ue,ee,be⟩ := expand_eval codes scalars he
    obtain ⟨ub,eb,bb⟩ := expand_eval codes scalars hb
    exact ⟨_,Eval.letE ee eb,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | @call env args label es body v ta tb ha code hb =>
    obtain ⟨ua,ea,ba⟩ := expand_evals codes scalars ha
    obtain ⟨ub,eb,bb⟩ := expand_eval codes scalars hb
    exact ⟨_,Eval.call ea (codes label body code) eb,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
termination_by t
decreasing_by all_goals (try unfold scalarCost); all_goals omega

theorem expand_evals {p q : Program} (codes : RefinesCode p q) (scalars : ScalarCode q)
    {env vs : List Value} {es : List Expr} {t : Nat} (ev : Evals p env es vs t) :
    ∃ u, Evals q (env.map binaryTree) (expandExprs es) (vs.map binaryTree) u ∧ u ≤ expansionFactor q*t := by
  have hC := (expansion_factor_bounds q).1
  cases ev with
  | nil env => exact ⟨1,Evals.nil _,by simpa only [Nat.mul_one] using hC⟩
  | cons he hs =>
    obtain ⟨ue,ee,be⟩ := expand_eval codes scalars he
    obtain ⟨us,es,bs⟩ := expand_evals codes scalars hs
    exact ⟨_,Evals.cons ee es,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
termination_by t
decreasing_by all_goals omega
end

end SmallDiameterColoring.SIM16.Expansion
end

-- Archival module: BinarySafety16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14

def BitValue : Value → Prop
  | .nat n => n ≤ 1
  | .nil => True
  | .pair a b => BitValue a ∧ BitValue b

mutual
def bitCode : Expr → Bool
  | .var _ | .nil => true
  | .lit n => decide (n ≤ 1)
  | .pair a b | .letE a b => bitCode a && bitCode b
  | .fst a | .snd a | .isnil a => bitCode a
  | .bin _ _ _ => false
  | .ite c a b => bitCode c && (bitCode a && bitCode b)
  | .call _ es => bitCodes es
def bitCodes : List Expr → Bool
  | [] => true
  | e::es => bitCode e && bitCodes es
end

def BitProgram (p : Program) : Prop :=
  ∀ label body, lookup p label=some body → bitCode body=true

theorem wordVal_bitValue (xs : List Bool) : BitValue (wordVal xs) := by
  induction xs with
  | nil => trivial
  | cons b bs ih => cases b <;> exact ⟨by simp [BitValue,boolVal],ih⟩

private theorem and_parts (a b : Bool) (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

-- Structural preservation excludes hidden large-natural instructions even in
-- called procedures. It is an audit invariant, not a Turing simulation claim.
mutual
theorem eval_bitValue {p : Program} {env : List Value} {e : Expr} {v : Value} {t : Nat}
    (run : Eval p env e v t) (hp : BitProgram p) (hc : bitCode e=true)
    (hi : ∀ x∈env,BitValue x) : BitValue v := by
  cases run with
  | var hv => exact hi _ (List.mem_of_getElem? hv)
  | lit env n => simpa only [bitCode,decide_eq_true_eq] using hc
  | nil => trivial
  | pair ha hb =>
    have hs := and_parts _ _ hc
    exact ⟨eval_bitValue ha hp hs.1 hi,eval_bitValue hb hp hs.2 hi⟩
  | fst he => exact (eval_bitValue he hp hc hi).1
  | snd he => exact (eval_bitValue he hp hc hi).2
  | isnil_nil he => exact by change (1 : Nat)≤1; omega
  | isnil_nat he => exact by change (0 : Nat)≤1; omega
  | isnil_pair he => exact by change (0 : Nat)≤1; omega
  | bin op ha hb => simp only [bitCode,Bool.false_eq_true] at hc
  | ite_zero hcond hno =>
    have hs := and_parts _ _ hc
    exact eval_bitValue hno hp (and_parts _ _ hs.2).2 hi
  | ite_pos hn hcond hyes =>
    have hs := and_parts _ _ hc
    exact eval_bitValue hyes hp (and_parts _ _ hs.2).1 hi
  | letE he hb =>
    have hs := and_parts _ _ hc
    have hv := eval_bitValue he hp hs.1 hi
    apply eval_bitValue hb hp hs.2
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · simpa only [h] using hv
    · exact hi x h
  | call args code body =>
    have hargs := evals_bitValue args hp hc hi
    exact eval_bitValue body hp (hp _ _ code) hargs
termination_by t
decreasing_by all_goals (try unfold scalarCost); all_goals omega

theorem evals_bitValue {p : Program} {env vs : List Value} {es : List Expr} {t : Nat}
    (run : Evals p env es vs t) (hp : BitProgram p) (hc : bitCodes es=true)
    (hi : ∀ x∈env,BitValue x) : ∀ x∈vs,BitValue x := by
  cases run with
  | nil => intro x hx; contradiction
  | cons he hs =>
    have hsafe := and_parts _ _ hc
    have hv := eval_bitValue he hp hsafe.1 hi
    have ht := evals_bitValue hs hp hsafe.2 hi
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · simpa only [h] using hv
    · exact ht x h
termination_by t
decreasing_by all_goals omega
end

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryExpansionSafety16.lean
section
namespace SmallDiameterColoring.SIM16.Expansion
open SIM14 Binary BinaryInput
set_option maxHeartbeats 2000000

theorem word_expr_bitCode (xs : List Bool) : bitCode (wordExpr xs)=true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simpa only [wordExpr,bitExpr,bitCode,Bool.true_and] using ih

theorem nat_expr_bitCode (n : Nat) : bitCode (natExpr n)=true := by
  simpa only [natExpr,bitCode,Bool.true_and] using word_expr_bitCode n.bits

mutual
theorem expand_expr_bitCode (e : Expr) : bitCode (expandExpr e)=true := by
  cases e with
  | var i => rfl
  | lit n => exact nat_expr_bitCode n
  | nil => rfl
  | pair a b => simp only [expandExpr,bitCode,expand_expr_bitCode a,expand_expr_bitCode b,Bool.true_and] <;> decide
  | fst a => exact expand_expr_bitCode a
  | snd a => exact expand_expr_bitCode a
  | isnil a => simp only [expandExpr,nilTestExpr,bitCode,expand_expr_bitCode a,nat_expr_bitCode,Bool.true_and]
  | bin op a b => simp only [expandExpr,scalarExpr,bitCode,bitCodes,expand_expr_bitCode a,expand_expr_bitCode b,Bool.true_and] <;> decide
  | ite c yes no => simp only [expandExpr,zeroExpr,bitCode,bitCodes,expand_expr_bitCode c,expand_expr_bitCode yes,expand_expr_bitCode no,Bool.true_and]
  | letE a b => simp only [expandExpr,bitCode,expand_expr_bitCode a,expand_expr_bitCode b,Bool.true_and]
  | call label args => exact expand_exprs_bitCodes args
termination_by sizeOf e
decreasing_by all_goals simp_wf; all_goals omega

theorem expand_exprs_bitCodes (es : List Expr) : bitCodes (expandExprs es)=true := by
  cases es with
  | nil => rfl
  | cons e es => simp only [expandExprs,bitCodes,expand_expr_bitCode e,expand_exprs_bitCodes es,Bool.true_and]
termination_by sizeOf es
decreasing_by all_goals simp_wf; all_goals omega
end

theorem expanded_prefix_refines (p micro : Program) : RefinesCode p (expandProgram p++micro) := by
  induction p with
  | nil => intro label body h; simp [lookup] at h
  | cons item tail ih =>
    rcases item with ⟨key,original⟩
    intro label body h
    by_cases hk : key=label
    · subst key
      have same : original=body := by simpa [lookup] using h
      subst body
      simp [expandProgram,lookup]
    · have ht : lookup tail label=some body := by simpa [lookup,hk] using h
      simpa [expandProgram,lookup,hk] using ih label body ht

end SmallDiameterColoring.SIM16.Expansion
end

-- Archival module: BinaryArithmeticCatalog16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14

def arithmeticEntries : Program := basicEntries++productEntries16++[(455,normalizeBody16)]

theorem arithmetic_entries_length : arithmeticEntries.length=17 := rfl
theorem arithmetic_labels_unique : (arithmeticEntries.map Prod.fst).Nodup := by decide
theorem arithmetic_bitCode : arithmeticEntries.all (fun entry => bitCode entry.2)=true := by decide

theorem arithmetic_scalar_code : ScalarCode arithmeticEntries := by
  iterate 4 (all_goals (try constructor))
  all_goals rfl

theorem closed_scalar_execution (op : BinOp) (a b : Nat) :
    ∃ t, Eval arithmeticEntries [wordVal a.bits,wordVal b.bits] (scalarExpr op (.var 0) (.var 1))
      (wordVal (evalOp op a b).bits) t ∧
      t ≤ 3+50000*(arithmeticEntries.length+1)*scalarCost op a b :=
  scalar_execution arithmetic_scalar_code op [wordVal a.bits,wordVal b.bits] (.var 0) (.var 1) a b 1 2
    (Eval.var rfl) (Eval.var rfl)

end SmallDiameterColoring.SIM16.Binary
end

-- Archival module: BinaryHeapSafety16.lean
section
namespace SmallDiameterColoring.SIM16.Binary
open SIM14 CommonMemory14

def BooleanCell : Cell → Prop
  | .atom n => n ≤ 1
  | .pair _ _ => True

def BooleanHeap (h : Heap) : Prop := ∀ c∈h,BooleanCell c

theorem boolean_allocate {h : Heap} {c : Cell} (hh : BooleanHeap h) (hc : BooleanCell c) :
    BooleanHeap (allocate h c).memory := by
  rw [allocate_memory]
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hh x h
  · simpa only [List.mem_singleton.mp h] using hc

theorem boolean_initialize (h : Heap) (v : Value) (hh : BooleanHeap h) (hv : BitValue v) :
    BooleanHeap (initialize15 h v).memory := by
  induction v generalizing h with
  | nil => exact hh
  | nat n => exact boolean_allocate hh hv
  | pair a b ia ib =>
    have left := ia h hh hv.1
    have right := ib (initialize15 h a).memory left hv.2
    exact boolean_allocate right True.intro

private theorem parts (a b : Bool) (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

private theorem allocation_positive (h : Heap) (c : Cell) : 0<(allocate h c).cost := by
  cases h <;> simp only [allocate] <;> omega

-- This invariant concerns the actual pointer heap, not only the semantic
-- result. References stay Nat in RAM14; their binary refinement is separate.
mutual
theorem heap_eval_boolean {p : Program} {h h' : Heap} {env out t : Nat} {e : Expr}
    (run : HeapEval p h env e h' out t) (hp : BitProgram p) (hc : bitCode e=true)
    (hh : BooleanHeap h) : BooleanHeap h' := by
  cases run with
  | var => exact hh
  | lit h env n =>
    apply boolean_allocate hh
    simpa only [bitCode,decide_eq_true_eq] using hc
  | nil => exact hh
  | @pair h env a b h₁ h₂ x y ta tb ha hb =>
    have allocationPos := allocation_positive h₂ (.pair x y)
    have hs := parts _ _ hc
    exact boolean_allocate (heap_eval_boolean hb hp hs.2 (heap_eval_boolean ha hp hs.1 hh)) True.intro
  | fst he hr => exact heap_eval_boolean he hp hc hh
  | snd he hr => exact heap_eval_boolean he hp hc hh
  | isnil_zero he => exact boolean_allocate (heap_eval_boolean he hp hc hh) (by change (1 : Nat)≤1; omega)
  | isnil_pos he hn => exact boolean_allocate (heap_eval_boolean he hp hc hh) (by change (0 : Nat)≤1; omega)
  | bin op ha hb rx ry => simp only [bitCode,Bool.false_eq_true] at hc
  | ite_zero he hr hn =>
    have hs := parts _ _ hc
    exact heap_eval_boolean hn hp (parts _ _ hs.2).2 (heap_eval_boolean he hp hs.1 hh)
  | ite_pos hne he hr hy =>
    have hs := parts _ _ hc
    exact heap_eval_boolean hy hp (parts _ _ hs.2).1 (heap_eval_boolean he hp hs.1 hh)
  | letE he hb =>
    have hs := parts _ _ hc
    exact heap_eval_boolean hb hp hs.2 (boolean_allocate (heap_eval_boolean he hp hs.1 hh) True.intro)
  | call ha code hb => exact heap_eval_boolean hb hp (hp _ _ code) (heap_evals_boolean ha hp hc hh)
termination_by t
decreasing_by
  all_goals omega

theorem heap_evals_boolean {p : Program} {h h' : Heap} {env out t : Nat} {es : List Expr}
    (run : HeapEvals p h env es h' out t) (hp : BitProgram p) (hc : bitCodes es=true)
    (hh : BooleanHeap h) : BooleanHeap h' := by
  cases run with
  | nil => exact hh
  | cons he hs =>
    have hc' := parts _ _ hc
    exact boolean_allocate (heap_evals_boolean hs hp hc'.2 (heap_eval_boolean he hp hc'.1 hh)) True.intro
termination_by t
decreasing_by all_goals omega
end

theorem restricted_eval_boolean_heap {p : Program} {env : List Value} {e : Expr} {v : Value} {t : Nat}
    (ev : Eval p env e v t) (hp : BitProgram p) (hc : bitCode e=true)
    (h : Heap) (root : Nat) (hr : EnvRoot h env root) (hh : BooleanHeap h) :
    ∃ h' out ticks, HeapEval p h root e h' out ticks ∧ Represents h' out v ∧ BooleanHeap h' := by
  obtain ⟨h',out,ticks,he,rep,growth⟩ := eval_heap_exists ev h root hr
  exact ⟨h',out,ticks,he,rep,heap_eval_boolean he hp hc hh⟩

end SmallDiameterColoring.SIM16.Binary
end
