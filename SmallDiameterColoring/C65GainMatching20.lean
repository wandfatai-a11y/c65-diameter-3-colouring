import SmallDiameterColoring.C65GainSupport20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def tripleValue20 (t : Triple20) : Value := moveVal (t.1.val,t.2.1.val,t.2.2.val)
def triplesValue20 (ts : List Triple20) : Value := listVal (ts.map tripleValue20)
def matchingValue20 : Option Triple20 → Value
  | none => .nil
  | some t => .pair (tripleValue20 t) .nil

def findMatching20 {n : Nat} (s : Flat19 n) (u v : Fin n) (ts : List Triple20) : Option Triple20 :=
  ts.find? (witness20 s u v)

def matching20 {n : Nat} (s : Flat19 n) (u v : Fin n) : Option Triple20 :=
  findMatching20 s u v triples20

theorem matching_source20 {n : Nat} (s : Flat19 n) (u v : Fin n) :
    matching20 s u v=(Phase18.palettes18.find? (fun g => decide (StrongWitness ((decode19 s).forbidden u v) g))).map tripleOf20 := by
  unfold matching20 findMatching20
  rw [←palette_words20,List.find?_map]
  simp only [Function.comp_def,witness_spec20,palettes20]

def preferredWords20 {n : Nat} (s : Flat19 n) (u v : Fin n) : Triple20 :=
  (matching20 s u v).getD (0,1,2)

theorem preferred_source20 {n : Nat} (s : Flat19 n) (u v : Fin n) :
    preferredWords20 s u v=tripleOf20 (Phase18.preferred18 (decode19 s) u v) := by
  unfold preferredWords20 Phase18.preferred18
  rw [matching_source20]
  cases found : Phase18.palettes18.find? (fun g => decide (StrongWitness ((decode19 s).forbidden u v) g)) <;> rfl

theorem matching_complete20 {n : Nat} (s : Flat19 n) (u v : Fin n) :
    (matching20 s u v).isSome=true ↔ ∃g : Palette,StrongWitness ((decode19 s).forbidden u v) g := by
  simp only [matching20,findMatching20,List.find?_isSome]
  constructor
  · intro found
    obtain ⟨t,ht,works⟩:=found
    obtain ⟨g,eq⟩:=triple_realized20 t ht
    refine ⟨g,?_⟩
    rw [←eq,witness_spec20] at works
    exact of_decide_eq_true works
  · rintro ⟨g,works⟩
    exact ⟨tripleOf20 g,triple_complete20 g,by rw [witness_spec20];exact decide_eq_true works⟩

theorem matching_sound20 {n : Nat} (s : Flat19 n) (u v : Fin n) (t : Triple20)
    (found : matching20 s u v=some t) :
    ∃g : Palette,tripleOf20 g=t ∧ StrongWitness ((decode19 s).forbidden u v) g := by
  have member:=List.mem_of_find?_eq_some found
  have works:=List.find?_some found
  obtain ⟨g,eq⟩:=triple_realized20 t member
  refine ⟨g,eq,?_⟩
  rw [←eq,witness_spec20] at works
  exact of_decide_eq_true works

def witnessArguments20 : List Expr := [.var 0,.var 1,.fst (.fst (.var 2)),
  .fst (.snd (.fst (.var 2))),.snd (.snd (.fst (.var 2))),.var 3]

def findMatchingBody20 : Expr :=
  .ite (.isnil (.var 2)) .nil
    (.ite (.call 9600 witnessArguments20)
      (.pair (.fst (.var 2)) .nil)
      (.call 9601 [.var 0,.var 1,.snd (.var 2),.var 3]))

def findFee20 (p : Program) (n : Nat) : Nat := witnessFee20 p n+2*p.length+100

theorem find_matching_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (hw : lookup p 9600=some witnessBody20) (hf : lookup p 9601=some findMatchingBody20)
    (s : Flat19 n) (bound : ∀x∈s.tables,x.1≤3*n+3 ∧ x.2≤3*n+3)
    (u v : Fin n) (ts : List Triple20) :
    BoundedRun p [.nat u.val,.nat v.val,triplesValue20 ts,pairsVal s.tables] findMatchingBody20
      (matchingValue20 (findMatching20 s u v ts)) ((ts.length+1)*findFee20 p n*(s.tables.length+1)) := by
  induction ts with
  | nil =>
    refine ⟨7,?_,?_⟩
    · simpa only [findMatchingBody20,findMatching20,List.find?_nil,matchingValue20,Nat.size_one] using
        (Eval.ite_pos (no:=.ite (.call 9600 witnessArguments20) (.pair (.fst (.var 2)) .nil)
          (.call 9601 [.var 0,.var 1,.snd (.var 2),.var 3])) (by decide)
          (Eval.isnil_nil (Eval.var (p:=p) (env:=[.nat u.val,.nat v.val,triplesValue20 [],pairsVal s.tables]) (i:=2) rfl)) (Eval.nil _))
    · simp only [List.length_nil,Nat.zero_add,Nat.one_mul]
      unfold findFee20
      nlinarith
  | cons t ts ih =>
    obtain ⟨tw,wt,wCost⟩:=witness_execution20 p h0 s bound u v t
    obtain ⟨tr,rec,rCost⟩:=ih
    let env:=[Value.nat u.val,.nat v.val,triplesValue20 (t::ts),pairsVal s.tables]
    have args : Evals p env witnessArguments20
        [.nat u.val,.nat v.val,.nat t.1.val,.nat t.2.1.val,.nat t.2.2.val,pairsVal s.tables] 31 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
        (Evals.cons (Eval.fst (Eval.fst (Eval.var rfl)))
          (Evals.cons (Eval.fst (Eval.snd (Eval.fst (Eval.var rfl))))
            (Evals.cons (Eval.snd (Eval.snd (Eval.fst (Eval.var rfl)))) (Evals.cons (Eval.var rfl) (Evals.nil _))))))
    have callW:=Eval.call args hw wt
    have test : Eval p env (.isnil (.var 2)) (.nat 0) 4 := Eval.isnil_pair (Eval.var rfl)
    cases found:witness20 s u v t with
    | true =>
      rw [found] at callW
      have returned : Eval p env (.pair (.fst (.var 2)) .nil) (.pair (tripleValue20 t) .nil) 6 :=
        Eval.pair (Eval.fst (Eval.var rfl)) (Eval.nil _)
      have run:=Eval.ite_zero (yes:=.nil) test
        (Eval.ite_pos (no:=.call 9601 [.var 0,.var 1,.snd (.var 2),.var 3]) (by decide) callW returned)
      refine ⟨4+(31+tw+p.length+1+6+Nat.size 1+1)+1,?_,?_⟩
      · simpa only [findMatchingBody20,findMatching20,List.find?_cons,found,↓reduceIte,matchingValue20] using run
      · simp only [List.length_cons,Nat.size_one]
        have scale:=Nat.mul_le_mul_right (findFee20 p n*(s.tables.length+1)) (show 1≤ts.length+1+1 by omega)
        apply le_trans ?_ (by simpa only [Nat.one_mul,Nat.mul_assoc] using scale)
        unfold findFee20
        nlinarith
    | false =>
      rw [found] at callW
      have recArgs : Evals p env [.var 0,.var 1,.snd (.var 2),.var 3]
          [.nat u.val,.nat v.val,triplesValue20 ts,pairsVal s.tables] 16 :=
        Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl))
          (Evals.cons (Eval.var rfl) (Evals.nil _))))
      have callRec:=Eval.call recArgs hf rec
      have run:=Eval.ite_zero (yes:=.nil) test
        (Eval.ite_zero (yes:=.pair (.fst (.var 2)) .nil) callW callRec)
      refine ⟨4+((31+tw+p.length+1)+(16+tr+p.length+1)+1)+1,?_,?_⟩
      · simpa only [findMatchingBody20,findMatching20,List.find?_cons,found,Bool.false_eq_true,↓reduceIte] using run
      · simp only [List.length_cons]
        unfold findFee20 at rCost ⊢
        nlinarith

end SmallDiameterColoring.D3C65.Gain.Physical20
