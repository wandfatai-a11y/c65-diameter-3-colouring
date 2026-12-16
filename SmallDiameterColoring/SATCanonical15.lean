import SmallDiameterColoring.SATEquality15

namespace SmallDiameterColoring.SIM14.SAT

open Arithmetic

def literalsBody15 : Expr :=
  .ite (.isnil (.var 0)) .nil
    (.pair (.pair (.lit 1) (.pair (.fst (.var 0)) (.lit 0)))
      (.pair (.pair (.lit 1) (.pair (.fst (.var 0)) (.lit 1))) (.call 165 [.snd (.var 0)])))

def literalAtoms15 {n : Nat} (vs : List (Fin n)) : List (TwoSAT.Atom n) :=
  vs.flatMap (fun v => [.literal v false,.literal v true])

def literalsTime15 (p : Program) (m : Nat) : Nat := 5+m*(p.length+25)

theorem literals_body_execution15 (p : Program) (hl : lookup p 165=some literalsBody15)
    {n : Nat} (vs : List (Fin n)) :
    Eval p [listVal (vs.map (fun v => Value.nat v.val))] literalsBody15
      (atomsVal (literalAtoms15 vs)) (literalsTime15 p vs.length) := by
  induction vs with
  | nil =>
    have hc : Eval p [listVal []] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .pair (.pair (.lit 1) (.pair (.fst (.var 0)) (.lit 0)))
      (.pair (.pair (.lit 1) (.pair (.fst (.var 0)) (.lit 1))) (.call 165 [.snd (.var 0)])))
      (by decide : (1:Nat)≠0) hc (Eval.nil _)
    simpa [literalsBody15,literalsTime15,literalAtoms15,atomsVal,listVal] using h
  | cons v vs ih =>
    let env := [listVal ((v::vs).map (fun v => Value.nat v.val))]
    have hh : Eval p env (.fst (.var 0)) (.nat v.val) 2 := Eval.fst (Eval.var rfl)
    have hf : Eval p env (.pair (.lit 1) (.pair (.fst (.var 0)) (.lit 0)))
        (atomVal (TwoSAT.Atom.literal v false)) 7 := by
      simpa using Eval.pair (Eval.lit env 1) (Eval.pair hh (Eval.lit env 0))
    have ht : Eval p env (.pair (.lit 1) (.pair (.fst (.var 0)) (.lit 1)))
        (atomVal (TwoSAT.Atom.literal v true)) 8 := by
      simpa using Eval.pair (Eval.lit env 1) (Eval.pair hh (Eval.lit env 1))
    have ha : Evals p env [.snd (.var 0)] [listVal (vs.map (fun v => Value.nat v.val))] 4 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)
    have hc : Eval p env (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have h := Eval.ite_zero (yes := .nil) hc (Eval.pair hf (Eval.pair ht (Eval.call ha hl ih)))
    convert h using 1 <;> simp [env,literalsBody15,literalsTime15,literalAtoms15,atomsVal,listVal,atomVal] <;> ring

def atomUniverseBody15 : Expr :=
  .letE (.call 101 [.var 0])
    (.letE (.call 165 [.var 0])
      (.pair (.pair (.lit 0) (.lit 0)) (.pair (.pair (.lit 0) (.lit 1)) (.var 0))))

def atomUniverseTime15 (p : Program) (n : Nat) : Nat := rangeTime p n+literalsTime15 p n+2*p.length+20

theorem atomUniverse_body_execution15 (p : Program)
    (ha : lookup p 100=some appendBody) (hr : lookup p 101=some rangeBody)
    (hl : lookup p 165=some literalsBody15) (n : Nat) :
    Eval p [.nat n] atomUniverseBody15 (atomsVal (TwoSAT.atomUniverseC n).1) (atomUniverseTime15 p n) := by
  have hre := range_body_execution p ha hr n
  have har : Evals p [.nat n] [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have hrc := Eval.call har hr hre
  have hle := literals_body_execution15 p hl (List.finRange n)
  have hmap : (List.finRange n).map (fun v => Value.nat v.val)=(List.range n).map Value.nat := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Value.nat) (List.map_coe_finRange n)
  rw [hmap] at hle
  have hal : Evals p [listVal ((List.range n).map Value.nat),.nat n] [.var 0]
      [listVal ((List.range n).map Value.nat)] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have hlc := Eval.call hal hl hle
  let env := [atomsVal (literalAtoms15 (List.finRange n)),listVal ((List.range n).map Value.nat),Value.nat n]
  have hf : Eval p env (.pair (.lit 0) (.lit 0)) (atomVal (TwoSAT.Atom.constant false : TwoSAT.Atom n)) 3 := by
    simpa using Eval.pair (Eval.lit env 0) (Eval.lit env 0)
  have ht : Eval p env (.pair (.lit 0) (.lit 1)) (atomVal (TwoSAT.Atom.constant true : TwoSAT.Atom n)) 4 := by
    simpa using Eval.pair (Eval.lit env 0) (Eval.lit env 1)
  have htail : Eval p env (.var 0) (atomsVal (literalAtoms15 (List.finRange n))) 1 := Eval.var rfl
  have h := Eval.letE hrc (Eval.letE hlc (Eval.pair hf (Eval.pair ht htail)))
  convert h using 1 <;>
    simp [atomUniverseBody15,atomUniverseTime15,TwoSAT.atomUniverseC_result,TwoSAT.atomUniverse,
      literalAtoms15,atomsVal,atomVal,listVal] <;> ring

def filterAfter15 : Expr := .ite (.var 1) (.pair (.fst (.var 3)) (.var 0)) (.var 0)

def filterMemBody15 : Expr :=
  .ite (.isnil (.var 1)) .nil
    (.letE (.call 169 [.fst (.var 1),.var 0])
      (.letE (.call 170 [.var 1,.snd (.var 2)]) filterAfter15))

def filterBudget15 (p : Program) (n m k : Nat) : Nat :=
  (k+1)*(clauseMemBudget15 p n m+2*p.length+50)

def filterFactor15 (p : Program) (n : Nat) : Nat := clauseEqualityBudget15 p n+4*p.length+90

theorem filterMem_source_execution15 (p : Program)
    (ha : lookup p 167=some atomEqBody15) (he : lookup p 168=some clauseEqBody15)
    (hm : lookup p 169=some clauseMemBody15) (hf : lookup p 170=some filterMemBody15)
    {n : Nat} (f pool : TwoSAT.Formula n) :
    ∃ t, Eval p [formulaVal f,formulaVal pool] filterMemBody15 (formulaVal (TwoSAT.filterMemC f pool).1) t ∧
      t≤filterFactor15 p n*(TwoSAT.filterMemC f pool).2 := by
  induction pool with
  | nil =>
    have hc : Eval p [formulaVal f,formulaVal (n := n) []] (.isnil (.var 1)) (.nat 1) 3 := Eval.isnil_nil (Eval.var rfl)
    have h := Eval.ite_pos (no := .letE (.call 169 [.fst (.var 1),.var 0])
      (.letE (.call 170 [.var 1,.snd (.var 2)]) filterAfter15)) (by decide : (1:Nat)≠0) hc (Eval.nil _)
    refine ⟨_,h,?_⟩
    simp only [TwoSAT.filterMemC,Nat.mul_one,Nat.size_one]
    unfold filterFactor15
    omega
  | cons cl pool ih =>
    obtain ⟨tm,htm,hbm⟩ := clauseMem_source_execution15 p ha he hm cl f
    obtain ⟨tr,htr,hbr⟩ := ih
    let tail := (TwoSAT.filterMemC f pool).1
    have hma : Evals p [formulaVal f,formulaVal (cl::pool)] [.fst (.var 1),.var 0] [clauseVal cl,formulaVal f] 7 :=
      Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _))
    have hmc := Eval.call hma hm htm
    have hra : Evals p [boolVal (decide (cl∈f)),formulaVal f,formulaVal (cl::pool)] [.var 1,.snd (.var 2)]
        [formulaVal f,formulaVal pool] 9 :=
      Evals.cons (Eval.var rfl) (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _))
    have hrc := Eval.call hra hf htr
    let env := [formulaVal tail,boolVal (decide (cl∈f)),formulaVal f,formulaVal (cl::pool)]
    have hx : Eval p [formulaVal f,formulaVal (cl::pool)] (.isnil (.var 1)) (.nat 0) 3 := Eval.isnil_pair (Eval.var rfl)
    by_cases hmem : cl∈f
    · have htest : Eval p env (.var 1) (.nat 1) 2 := by
        simpa [env,boolVal,hmem] using Eval.var (p := p) (rfl : env[1]?=some (boolVal (decide (cl∈f))))
      have hhead : Eval p env (.fst (.var 3)) (clauseVal cl) 5 := Eval.fst (Eval.var rfl)
      have htail : Eval p env (.var 0) (formulaVal tail) 1 := Eval.var rfl
      have hafter := Eval.ite_pos (no := .var 0) (by decide : (1:Nat)≠0) htest (Eval.pair hhead htail)
      have h := Eval.ite_zero (yes := .nil) hx (Eval.letE hmc (Eval.letE hrc hafter))
      refine ⟨tm+tr+2*p.length+35,?_,?_⟩
      · convert h using 1 <;> simp [filterMemBody15,filterAfter15,TwoSAT.filterMemC,Exec.memC_result,hmem,formulaVal,tail,listVal] <;> ring
      · simp only [TwoSAT.filterMemC] at *
        unfold filterFactor15 at *
        nlinarith
    · have htest : Eval p env (.var 1) (.nat 0) 2 := by
        simpa [env,boolVal,hmem] using Eval.var (p := p) (rfl : env[1]?=some (boolVal (decide (cl∈f))))
      have hafter := Eval.ite_zero (yes := .pair (.fst (.var 3)) (.var 0)) htest
        (Eval.var (p := p) (rfl : env[0]?=some (formulaVal tail)))
      have h := Eval.ite_zero (yes := .nil) hx (Eval.letE hmc (Eval.letE hrc hafter))
      refine ⟨tm+tr+2*p.length+28,?_,?_⟩
      · convert h using 1 <;> simp [filterMemBody15,filterAfter15,TwoSAT.filterMemC,Exec.memC_result,hmem,formulaVal,tail,listVal] <;> ring
      · simp only [TwoSAT.filterMemC] at *
        unfold filterFactor15 at *
        nlinarith

theorem filterMem_body_execution15 (p : Program)
    (ha : lookup p 167=some atomEqBody15) (he : lookup p 168=some clauseEqBody15)
    (hm : lookup p 169=some clauseMemBody15) (hf : lookup p 170=some filterMemBody15)
    {n : Nat} (f pool : TwoSAT.Formula n) :
    ∃ t, Eval p [formulaVal f,formulaVal pool] filterMemBody15 (formulaVal (TwoSAT.filterMemC f pool).1) t ∧
      t≤filterFactor15 p n*(pool.length*(f.length+3)+1) := by
  obtain ⟨t,ht,hb⟩ := filterMem_source_execution15 p ha he hm hf f pool
  exact ⟨t,ht,hb.trans (Nat.mul_le_mul_left _ (TwoSAT.filterMemC_bound f pool))⟩

def canonicalBody15 : Expr :=
  .letE (.call 166 [.var 1])
    (.letE (.call 163 [.var 0,.var 0]) (.call 170 [.var 2,.var 0]))

def canonicalFactor15 (p : Program) (n : Nat) : Nat :=
  atomUniverseTime15 p n+crossTime15 p (2+2*n) (2+2*n)+3*p.length+21+filterFactor15 p n

theorem canonical_source_execution15 (p : Program)
    (hap : lookup p 100=some appendBody) (hra : lookup p 101=some rangeBody)
    (hl : lookup p 165=some literalsBody15) (hu : lookup p 166=some atomUniverseBody15)
    (ha : lookup p 167=some atomEqBody15) (he : lookup p 168=some clauseEqBody15)
    (hm : lookup p 169=some clauseMemBody15) (hf : lookup p 170=some filterMemBody15)
    (hrow : lookup p 162=some crossRowBody15) (hcross : lookup p 163=some crossBody15)
    (n : Nat) (f : TwoSAT.Formula n) :
    ∃ t, Eval p [formulaVal f,.nat n] canonicalBody15 (formulaVal (TwoSAT.canonicalC f).1) t ∧
      t≤canonicalFactor15 p n*((TwoSAT.canonicalC f).2+1) := by
  have hue := atomUniverse_body_execution15 p hap hra hl n
  have hua : Evals p [formulaVal f,.nat n] [.var 1] [.nat n] 4 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have huc := Eval.call hua hu hue
  let atoms := (TwoSAT.atomUniverseC n).1
  have hce := cross_body_execution15 p hrow hcross hap (atoms.map atomVal) (atoms.map atomVal)
  rw [cross_values_atoms15] at hce
  have hpool : sourceCross15 atoms atoms=TwoSAT.clauseUniverse n := by simp [atoms,TwoSAT.atomUniverseC_result,sourceCross15,TwoSAT.clauseUniverse]
  rw [hpool] at hce
  have hca : Evals p [atomsVal atoms,formulaVal f,.nat n] [.var 0,.var 0] [atomsVal atoms,atomsVal atoms] 5 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hcc := Eval.call hca hcross hce
  obtain ⟨tf,htf,hbf⟩ := filterMem_source_execution15 p ha he hm hf f (TwoSAT.clauseUniverse n)
  have hfa : Evals p [formulaVal (TwoSAT.clauseUniverse n),atomsVal atoms,formulaVal f,.nat n]
      [.var 2,.var 0] [formulaVal f,formulaVal (TwoSAT.clauseUniverse n)] 7 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hfc := Eval.call hfa hf htf
  have h := Eval.letE huc (Eval.letE hcc hfc)
  refine ⟨atomUniverseTime15 p n+crossTime15 p (2+2*n) (2+2*n)+tf+3*p.length+21,?_,?_⟩
  · convert h using 1 <;>
      simp only [canonicalBody15,TwoSAT.canonicalC,TwoSAT.clauseUniverseC_result,
        formulaVal,atomsVal,List.length_map,atoms,TwoSAT.atomUniverseC_result,TwoSAT.atomUniverse_length] <;> ring
  · have hpoolcost : (TwoSAT.filterMemC f (TwoSAT.clauseUniverse n)).2+1≤(TwoSAT.canonicalC f).2+1 := by
      simp only [TwoSAT.canonicalC,TwoSAT.clauseUniverseC_result]
      omega
    have hmajor : tf≤filterFactor15 p n*((TwoSAT.canonicalC f).2+1) :=
      hbf.trans (Nat.mul_le_mul_left _ (by omega))
    have hpos : 1≤(TwoSAT.canonicalC f).2+1 := by omega
    unfold canonicalFactor15
    nlinarith

end SmallDiameterColoring.SIM14.SAT
