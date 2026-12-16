import SmallDiameterColoring.C65OrdinaryHits19

namespace SmallDiameterColoring.D3C65.Ordinary20
open Exec D3 SIM14 SIM14.Propagation
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def allColors20 (f : Color → Bool) : Bool := f 0 && f 1 && f 2
def anyColors20 (f : Color → Bool) : Bool := f 0 || f 1 || f 2

theorem all_colors_true20 (f : Color → Bool) : allColors20 f=true ↔ ∀c,f c=true := by
  simp only [allColors20,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩ k;fin_cases k <;> assumption
  · intro h;exact ⟨⟨h 0,h 1⟩,h 2⟩

theorem any_colors_true20 (f : Color → Bool) : anyColors20 f=true ↔ ∃c,f c=true := by
  simp only [anyColors20,Bool.or_eq_true]
  constructor
  · rintro ((a|b)|c)
    · exact ⟨0,a⟩
    · exact ⟨1,b⟩
    · exact ⟨2,c⟩
  · rintro ⟨c,h⟩;fin_cases c <;> tauto

def orExpr20 (a b : Expr) : Expr := .ite a (.lit 1) b
def notExpr20 (a : Expr) : Expr := .bin .eq a (.lit 0)
def allColorsExpr20 (f : Color → Expr) : Expr := andExpr (andExpr (f 0) (f 1)) (f 2)
def anyColorsExpr20 (f : Color → Expr) : Expr := orExpr20 (orExpr20 (f 0) (f 1)) (f 2)

private theorem and_run20 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (andExpr a b) (boolVal (x&&y)) (A+B+3) := by
  obtain ⟨ta,ha,hA⟩ := ha;obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=b) ha (Eval.lit env 0),by simp;omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=.lit 0) (by decide) ha hb,by simp;omega⟩

private theorem or_run20 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (orExpr20 a b) (boolVal (x||y)) (A+B+6) := by
  obtain ⟨ta,ha,hA⟩ := ha;obtain ⟨tb,hb,hB⟩ := hb
  cases x with
  | false => exact ⟨_,Eval.ite_zero (yes:=.lit 1) ha hb,by omega⟩
  | true => exact ⟨_,Eval.ite_pos (no:=b) (by decide) ha (Eval.lit env 1),by simp;omega⟩

private theorem all_run20 {p : Program} {env : List Value} (e : Color → Expr) (f : Color → Bool) (B : Nat)
    (runs : ∀c,BoundedRun p env (e c) (boolVal (f c)) B) :
    BoundedRun p env (allColorsExpr20 e) (boolVal (allColors20 f)) (3*B+6) := by
  obtain ⟨t,ht,hT⟩ := and_run20 (and_run20 (runs 0) (runs 1)) (runs 2)
  exact ⟨t,ht,by omega⟩

private theorem any_run20 {p : Program} {env : List Value} (e : Color → Expr) (f : Color → Bool) (B : Nat)
    (runs : ∀c,BoundedRun p env (e c) (boolVal (f c)) B) :
    BoundedRun p env (anyColorsExpr20 e) (boolVal (anyColors20 f)) (3*B+12) := by
  obtain ⟨t,ht,hT⟩ := or_run20 (or_run20 (runs 0) (runs 1)) (runs 2)
  exact ⟨t,ht,by omega⟩

private theorem bool_eq_run20 {p : Program} {env : List Value} {a b : Expr} {x y : Bool} {A B : Nat}
    (ha : BoundedRun p env a (boolVal x) A) (hb : BoundedRun p env b (boolVal y) B) :
    BoundedRun p env (.bin .eq a b) (boolVal (x==y)) (A+B+100) := by
  obtain ⟨ta,ha,hA⟩ := ha;obtain ⟨tb,hb,hB⟩ := hb
  refine ⟨ta+tb+scalarCost .eq (if x then 1 else 0) (if y then 1 else 0),?_,?_⟩
  · cases x <;> cases y <;> simpa [boolVal,evalOp] using Eval.bin .eq ha hb
  · have fee : scalarCost .eq (if x then 1 else 0) (if y then 1 else 0)≤100 := by
      cases x <;> cases y <;> norm_num [scalarCost,evalOp]
    omega

-- The expression arguments are syntax, expanded finitely at definition time.
def exactTwoExpr20 (vertexSlot : Nat) (first : Expr) (d : Color) : Expr :=
  allColorsExpr20 (fun k => .bin .eq (.call 0 [.pair (.var vertexSlot) (.lit k.val),.var 0])
    (orExpr20 (.bin .eq first (.lit k.val)) (.lit (if k=d then 1 else 0))))

def exactTwoBool20 {n : Nat} (s : State n) (x : Fin n) (c d : Color) : Bool :=
  allColors20 (fun k => decide ((x,k)∈s) == decide (k=c ∨ k=d))

theorem exact_two_value20 {n : Nat} (s : State n) (x : Fin n) (c d : Color) :
    exactTwoBool20 s x c d=true ↔ ∀k,sem s x k ↔ k=c ∨ k=d := by
  simp only [exactTwoBool20,all_colors_true20,beq_iff_eq]
  constructor
  · intro h k
    have eq := Bool.eq_iff_iff.mp (h k)
    simpa only [decide_eq_true_eq,sem] using eq
  · intro h k
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq,sem] using h k

def queryTariff20 (p : Program) (n L : Nat) : Nat := memFactor p (n+3)*(L+1)+p.length+1000

theorem exact_two_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (s : State n) (x : Fin n) (c d : Color) (env : List Value) (i : Nat)
    (hx : env[i]?=some (.nat x.val)) (hs : env[0]?=some (stateVal s))
    (first : Expr) (B : Nat) (firstRun : BoundedRun p env first (.nat c.val) B) :
    BoundedRun p env (exactTwoExpr20 i first d) (boolVal (exactTwoBool20 s x c d))
      (3*(queryTariff20 p n s.length+i+B+400)+6) := by
  apply all_run20
  intro k
  have rawQuery := stateQuery_execution p h0 (s.map indexPair) x.val k.val (n+3)
    (by have := x.isLt;omega) (by have := k.isLt;omega)
    (by intro a ha;obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ha;have := a.1.isLt;have := a.2.isLt;dsimp only [indexPair];omega)
    env i 0 hx hs
  obtain ⟨tq,hq,hQ⟩ := rawQuery
  have idx : (x.val,k.val)=indexPair (x,k) := rfl
  rw [idx,memC_indexPair] at hq hQ
  rw [memC_result] at hq
  have query : BoundedRun p env (.call 0 [.pair (.var i) (.lit k.val),.var 0]) (boolVal (decide ((x,k)∈s)))
      (queryTariff20 p n s.length+i) := by
    refine ⟨tq,?_,?_⟩
    · convert hq using 1
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
    have len := memC_bound (x,k) s
    have size : k.val.size≤2 := Nat.size_le.mpr (by have := k.isLt;norm_num;omega)
    unfold queryTariff20
    nlinarith
  obtain ⟨tc,hc,hC⟩ := firstRun
  have eqFee : scalarCost .eq c.val k.val≤eqBudget 2 := eq_scalar_bound _ _ _ (by have := c.isLt;omega) (by have := k.isLt;omega)
  have eqRun : BoundedRun p env (.bin .eq first (.lit k.val)) (boolVal (decide (k=c))) (B+220) := by
    refine ⟨tc+(k.val.size+1)+scalarCost .eq c.val k.val,?_,?_⟩
    · simpa [boolVal,evalOp,Fin.ext_iff,eq_comm] using Eval.bin .eq hc (Eval.lit env k.val)
    · have size : k.val.size≤2 := Nat.size_le.mpr (by have := k.isLt;norm_num;omega)
      norm_num [eqBudget] at eqFee
      omega
  have litRun : BoundedRun p env (.lit (if k=d then 1 else 0)) (boolVal (decide (k=d))) 2 := by
    by_cases h : k=d <;> simp only [h,ite_true,ite_false,decide_true,decide_false,boolVal] <;>
      exact ⟨_,Eval.lit _ _,by simp⟩
  obtain ⟨tor,ho,hO⟩ := or_run20 eqRun litRun
  have expected : (decide (k=c)||decide (k=d))=decide (k=c ∨ k=d) := by simp
  rw [expected] at ho
  obtain ⟨te,he,hE⟩ := bool_eq_run20 query ⟨tor,ho,hO⟩
  exact ⟨te,he,by omega⟩

def favorableCaseExpr20 (d e : Color) : Expr :=
  andExpr (andExpr (andExpr (notExpr20 (.bin .eq (.var 3) (.lit d.val)))
    (.lit (if d≠e then 1 else 0)))
    (exactTwoExpr20 1 (.var 3) d)) (exactTwoExpr20 2 (.lit d.val) e)

def favorableBody20 : Expr := anyColorsExpr20 (fun d => anyColorsExpr20 (fun e => favorableCaseExpr20 d e))

def favorableCaseBool20 {n : Nat} (s : State n) (x y : Fin n) (c d e : Color) : Bool :=
  decide (c≠d) && decide (d≠e) && exactTwoBool20 s x c d && exactTwoBool20 s y d e

def favorableBool20 {n : Nat} (s : State n) (x y : Fin n) (c : Color) : Bool :=
  anyColors20 (fun d => anyColors20 (fun e => favorableCaseBool20 s x y c d e))

theorem favorable_value20 {n : Nat} (s : State n) (x y : Fin n) (c : Color) :
    favorableBool20 s x y c=true ↔ Favorable s x y c := by
  simp only [favorableBool20,any_colors_true20,favorableCaseBool20,Bool.and_eq_true,
    decide_eq_true_eq,exact_two_value20,Favorable]
  tauto

def favorableTime20 (p : Program) (n L : Nat) : Nat := 100*queryTariff20 p n L+100000

theorem favorable_execution20 {n : Nat} (p : Program) (h0 : lookup p 0=some memPairBody)
    (s : State n) (x y : Fin n) (c : Color) :
    BoundedRun p [stateVal s,.nat x.val,.nat y.val,.nat c.val] favorableBody20
      (boolVal (decide (Favorable s x y c))) (favorableTime20 p n s.length) := by
  let env := [stateVal s,.nat x.val,.nat y.val,.nat c.val]
  let Q := queryTariff20 p n s.length
  let caseBudget := 2*(3*(Q+405)+6)+1000
  have casesRun : ∀d e,BoundedRun p env (favorableCaseExpr20 d e)
      (boolVal (favorableCaseBool20 s x y c d e)) caseBudget := by
    intro d e
    have cRun : BoundedRun p env (.var 3) (.nat c.val) 4 := ⟨4,Eval.var rfl,le_refl 4⟩
    have dRun : BoundedRun p env (.lit d.val) (.nat d.val) 3 := by
      refine ⟨_,Eval.lit _ _,?_⟩
      have size : d.val.size≤2 := Nat.size_le.mpr (by have := d.isLt;norm_num;omega)
      omega
    obtain ⟨tx,hx,hX⟩ := exact_two_execution20 p h0 s x c d env 1 rfl rfl (.var 3) 4 cRun
    obtain ⟨ty,hy,hY⟩ := exact_two_execution20 p h0 s y d e env 2 rfl rfl (.lit d.val) 3 dRun
    have compare : BoundedRun p env (.bin .eq (.var 3) (.lit d.val)) (boolVal (decide (c=d))) 224 := by
      have fee := eq_scalar_bound c.val d.val 2 (by have := c.isLt;omega) (by have := d.isLt;omega)
      refine ⟨4+(d.val.size+1)+scalarCost .eq c.val d.val,?_,?_⟩
      · simpa [evalOp,boolVal,Fin.ext_iff] using Eval.bin .eq (Eval.var (show env[3]?=some (.nat c.val) from rfl)) (Eval.lit env d.val)
      · have size : d.val.size≤2 := Nat.size_le.mpr (by have := d.isLt;norm_num;omega)
        norm_num [eqBudget] at fee
        omega
    have zero : BoundedRun p env (.lit 0) (boolVal false) 1 := ⟨_,Eval.lit _ _,by simp⟩
    obtain ⟨tn,hn,hN⟩ := bool_eq_run20 compare zero
    have neq : BoundedRun p env (notExpr20 (.bin .eq (.var 3) (.lit d.val))) (boolVal (decide (c≠d))) 325 := by
      refine ⟨tn,?_,hN⟩
      by_cases h : c=d <;> simpa [notExpr20,h] using hn
    have different : BoundedRun p env (.lit (if d≠e then 1 else 0)) (boolVal (decide (d≠e))) 2 := by
      by_cases h : d=e <;> simp [h,boolVal] <;>
        exact ⟨_,Eval.lit _ _,by simp⟩
    obtain ⟨t,ht,hT⟩ := and_run20 (and_run20 (and_run20 neq different) ⟨tx,hx,hX⟩) ⟨ty,hy,hY⟩
    refine ⟨t,ht,?_⟩
    dsimp only [caseBudget,Q] at *
    omega
  obtain ⟨t,ht,hT⟩ := any_run20 (fun d => anyColorsExpr20 (fun e => favorableCaseExpr20 d e))
    (fun d => anyColors20 (fun e => favorableCaseBool20 s x y c d e)) (3*caseBudget+12)
    (fun d => any_run20 _ _ caseBudget (casesRun d))
  have value : favorableBool20 s x y c=decide (Favorable s x y c) := by
    apply Bool.eq_iff_iff.mpr
    rw [favorable_value20,decide_eq_true_eq]
  refine ⟨t,?_,?_⟩
  · change Eval p env favorableBody20 (boolVal (favorableBool20 s x y c)) t at ht
    rw [value] at ht
    exact ht
  · unfold favorableTime20
    dsimp only [caseBudget,Q] at hT
    omega

def favorableProgram20 : Program := SIM14.Propagation.rulesProgram15++[(9300,favorableBody20)]

theorem concrete_favorable_execution20 {n : Nat} (s : State n) (x y : Fin n) (c : Color) :
    BoundedRun favorableProgram20 [stateVal s,.nat x.val,.nat y.val,.nat c.val] favorableBody20
      (boolVal (decide (Favorable s x y c))) (favorableTime20 favorableProgram20 n s.length) :=
  favorable_execution20 favorableProgram20 rfl s x y c

theorem favorable_time_polynomial20 (p : Program) (n N L : Nat) (hn : n≤N) (hL : L≤3*N) :
    favorableTime20 p n L≤1000000*(p.length+1)*(N+5)^4 := by
  calc
    _≤favorableTime20 p N (3*N) := by unfold favorableTime20 queryTariff20 memFactor eqBudget;gcongr
    _≤1000000*(p.length+1)*(N+5)^4 := by
      unfold favorableTime20 queryTariff20 memFactor eqBudget
      generalize p.length=P
      ring_nf
      omega

end SmallDiameterColoring.D3C65.Ordinary20
