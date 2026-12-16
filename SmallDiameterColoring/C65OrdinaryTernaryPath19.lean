import SmallDiameterColoring.C65OrdinaryRecognition19

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec D3 SIM14 SIM14.Propagation
set_option maxHeartbeats 2000000

def forallFinC19 {n : Nat} (f : Fin n → Costed.Run Bool) : Costed.Run Bool :=
  let vs := ofFnC (fun v : Fin n => v)
  let r := Costed.allM f vs.1
  (r.1,vs.2+r.2+1)

theorem forallFin_value19 {n : Nat} (f : Fin n → Costed.Run Bool) :
    (forallFinC19 f).1=true ↔ ∀v,(f v).1=true := by
  simp only [forallFinC19,(ofFnC_spec _).1,Costed.allM_value,List.all_eq_true]
  constructor
  · intro h v; exact h v (by simp [List.mem_ofFn])
  · intro h v _; exact h v

theorem forallFin_count19 {n : Nat} (f : Fin n → Costed.Run Bool) (B : Nat)
    (bounded : ∀v,(f v).2≤B) : (forallFinC19 f).2≤n*(B+2)+n+3 := by
  have h := Costed.allM_bound f (ofFnC (fun v : Fin n => v)).1 B (fun v _ => bounded v)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [forallFinC19,(ofFnC_spec _).1,(ofFnC_spec _).2]
  omega

def exactTwoC19 {n : Nat} (s : State n) (x : Fin n) (c d : Color) : Costed.Run Bool :=
  forallFinC19 (fun k : Color =>
    let q := membershipC19 (x,k) s
    (q.1==decide (k=c ∨ k=d),q.2+2*eqBudget 2+rulesProgram15.length+50))

theorem exactTwo_value19 {n : Nat} (s : State n) (x : Fin n) (c d : Color) :
    (exactTwoC19 s x c d).1=true ↔ ∀k,sem s x k ↔ k=c ∨ k=d := by
  rw [exactTwoC19,forallFin_value19]
  simp only [membership_value19,beq_iff_eq,decide_eq_decide,sem]

def exactTwoBudget19 (N L : Nat) : Nat :=
  3*(queryFee19 N*(L+1)+2*eqBudget 2+rulesProgram15.length+52)+6

theorem exactTwo_count19 {n N : Nat} (s : State n) (x : Fin n) (c d : Color) (hn : n≤N) :
    (exactTwoC19 s x c d).2≤exactTwoBudget19 N s.length := by
  have h := forallFin_count19 (fun k : Color =>
    let q := membershipC19 (x,k) s
    (q.1==decide (k=c ∨ k=d),q.2+2*eqBudget 2+rulesProgram15.length+50))
    (queryFee19 N*(s.length+1)+2*eqBudget 2+rulesProgram15.length+50) (by
      intro k
      have hm := membership_count19 (x,k) s hn (by omega : 3≤N+3)
      dsimp only
      omega)
  exact h

def favorableC19 {n : Nat} (s : State n) (x y : Fin n) (c : Color) : Costed.Run Bool :=
  existsFinC19 (fun d : Color => existsFinC19 (fun e : Color =>
    let a := exactTwoC19 s x c d
    let b := exactTwoC19 s y d e
    (decide (c≠d) && decide (d≠e) && a.1 && b.1,a.2+b.2+2*eqBudget 2+rulesProgram15.length+50)))

theorem favorable_value19 {n : Nat} (s : State n) (x y : Fin n) (c : Color) :
    (favorableC19 s x y c).1=true ↔ Favorable s x y c := by
  simp only [favorableC19,existsFin_value19,Bool.and_eq_true,decide_eq_true_eq,exactTwo_value19,Favorable]
  tauto

def favorableBudget19 (N L : Nat) : Nat :=
  3*(3*(2*exactTwoBudget19 N L+2*eqBudget 2+rulesProgram15.length+52)+8)+6

theorem favorable_count19 {n N : Nat} (s : State n) (x y : Fin n) (c : Color) (hn : n≤N) :
    (favorableC19 s x y c).2≤favorableBudget19 N s.length := by
  have inner : ∀d : Color,(existsFinC19 (fun e : Color =>
    let a := exactTwoC19 s x c d
    let b := exactTwoC19 s y d e
    (decide (c≠d) && decide (d≠e) && a.1 && b.1,a.2+b.2+2*eqBudget 2+rulesProgram15.length+50))).2≤
      3*(2*exactTwoBudget19 N s.length+2*eqBudget 2+rulesProgram15.length+52)+6 := by
    intro d
    apply existsFin_count19
    intro e
    have a := exactTwo_count19 s x c d hn
    have b := exactTwo_count19 s y d e hn
    dsimp only
    omega
  exact existsFin_count19 _ _ inner

def binary3PathC19 {n : Nat} (G : EGraph n) (s : State n) (v u x y : Fin n) : Costed.Run Bool :=
  let tv := ternaryC19 s v
  let tu := ternaryC19 s u
  let bx := binaryC19 s x
  let biny := binaryC19 s y
  let a := membershipC19 (v,x) G.edges
  let b := membershipC19 (x,y) G.edges
  let c := membershipC19 (y,u) G.edges
  (decide (u≠v) && tv.1 && tu.1 && bx.1 && biny.1 && a.1 && b.1 && c.1,
    tv.2+tu.2+bx.2+biny.2+a.2+b.2+c.2+scalarCost .eq u.val v.val+100)

theorem binary3Path_value19 {n : Nat} (G : EGraph n) (s : State n) (v u x y : Fin n) :
    (binary3PathC19 G s v u x y).1=true ↔ Binary3Path G s v u x y := by
  simp only [binary3PathC19,Bool.and_eq_true,decide_eq_true_eq,ternary_value19,binary_value19,
    membership_value19,Binary3Path,EGraph.graph]
  tauto

def binary3PathBudget19 (N L e : Nat) : Nat :=
  12*queryFee19 N*(L+1)+12*rulesProgram15.length+44000+3*queryFee19 N*(e+1)+eqBudget (N+3)+100

theorem binary3Path_count19 {n N : Nat} (G : EGraph n) (s : State n) (v u x y : Fin n) (hn : n≤N) :
    (binary3PathC19 G s v u x y).2≤binary3PathBudget19 N s.length G.edges.length := by
  have tv := ternary_count19 s v hn
  have tu := ternary_count19 s u hn
  have bx := binary_count19 s x hn
  have biny := binary_count19 s y hn
  have a := membership_count19 (v,x) G.edges hn (by omega : n≤N+3)
  have b := membership_count19 (x,y) G.edges hn (by omega : n≤N+3)
  have c := membership_count19 (y,u) G.edges hn (by omega : n≤N+3)
  have scalar := eq_scalar_bound u.val v.val (N+3) (by have:=u.isLt; omega) (by have:=v.isLt; omega)
  simp only [binary3PathC19,binary3PathBudget19]
  nlinarith

def dest3C19 {n : Nat} (G : EGraph n) (s : State n) (v u : Fin n) : Costed.Run Bool :=
  existsFinC19 (fun x => existsFinC19 (fun y => binary3PathC19 G s v u x y))

theorem dest3_value19 {n : Nat} (G : EGraph n) (s : State n) (v u : Fin n) :
    (dest3C19 G s v u).1=decide (Dest3 G s v u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [dest3C19,existsFin_value19,binary3Path_value19,decide_eq_true_eq,Dest3]

def dest3Budget19 (n N L e : Nat) : Nat :=
  n*(n*(binary3PathBudget19 N L e+2)+n+5)+n+3

theorem dest3_count19 {n N : Nat} (G : EGraph n) (s : State n) (v u : Fin n) (hn : n≤N) :
    (dest3C19 G s v u).2≤dest3Budget19 n N s.length G.edges.length := by
  apply existsFin_count19
  intro x
  exact existsFin_count19 _ _ (fun y => binary3Path_count19 G s v u x y hn)

def dest3CountC19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) : Costed.Run Nat :=
  let vs := ofFnC (fun u : Fin n => u)
  let r := countPC (fun u => dest3C19 G s v u) vs.1
  (r.1,vs.2+r.2+1)

theorem dest3Count_value19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) :
    (dest3CountC19 G s v).1=dest3Count G s v := by
  simp only [dest3CountC19,countPC_value,(ofFnC_spec _).1,dest3_value19,dest3Count,List.finRange]

def dest3CountBudget19 (n N L e : Nat) : Nat := n*(dest3Budget19 n N L e+5)+n+5

theorem dest3Count_count19 {n N : Nat} (G : EGraph n) (s : State n) (v : Fin n) (hn : n≤N) :
    (dest3CountC19 G s v).2≤dest3CountBudget19 n N s.length G.edges.length := by
  have h := countPC_bound (fun u => dest3C19 G s v u) (ofFnC (fun u : Fin n => u)).1
    (dest3Budget19 n N s.length G.edges.length) (fun u _ => dest3_count19 G s v u hn)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [dest3CountC19,dest3CountBudget19,(ofFnC_spec _).1,(ofFnC_spec _).2]
  omega

theorem dest3Count_polynomial19 {n N : Nat} (G : EGraph n) (s : State n) (v : Fin n)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    (dest3CountC19 G s v).2≤10000000000*(rulesProgram15.length+1)*(N+5)^10 := by
  have mono : dest3CountBudget19 n N s.length G.edges.length≤dest3CountBudget19 N N (3*N) (N*N) := by
    unfold dest3CountBudget19 dest3Budget19 binary3PathBudget19
    gcongr
  have poly : dest3CountBudget19 N N (3*N) (N*N)≤10000000000*(rulesProgram15.length+1)*(N+5)^10 := by
    unfold dest3CountBudget19 dest3Budget19 binary3PathBudget19 queryFee19 memFactor eqBudget
    generalize rulesProgram15.length=P
    ring_nf
    omega
  exact ((dest3Count_count19 G s v hn).trans mono).trans poly

end SmallDiameterColoring.D3C65.Ordinary19
