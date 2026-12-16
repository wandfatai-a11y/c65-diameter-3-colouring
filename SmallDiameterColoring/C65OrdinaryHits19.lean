import SmallDiameterColoring.C65OrdinaryTernaryPath19

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec D3 SIM14 SIM14.Propagation
set_option maxHeartbeats 2000000

def hit3C19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) : Costed.Run Bool :=
  existsFinC19 (fun x => existsFinC19 (fun y =>
    let path := binary3PathC19 G s v u x y
    let color := favorableC19 s x y c
    (path.1 && color.1,path.2+color.2+3)))

theorem hit3_value19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) :
    (hit3C19 G s v c u).1=true ↔ Hit3 G s v c u := by
  simp only [hit3C19,existsFin_value19,Bool.and_eq_true,binary3Path_value19,favorable_value19,Hit3]

def hit3Budget19 (n N L e : Nat) : Nat :=
  n*(n*(binary3PathBudget19 N L e+favorableBudget19 N L+5)+n+5)+n+3

theorem hit3_count19 {n N : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) (hn : n≤N) :
    (hit3C19 G s v c u).2≤hit3Budget19 n N s.length G.edges.length := by
  apply existsFin_count19
  intro x
  apply existsFin_count19
  intro y
  have path := binary3Path_count19 G s v u x y hn
  have color := favorable_count19 s x y c hn
  dsimp only
  omega

def hits3C19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) : Costed.Run Nat :=
  let vs := ofFnC (fun u : Fin n => u)
  let r := countPC (fun u => hit3C19 G s v c u) vs.1
  (r.1,vs.2+r.2+1)

theorem hits3_value19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    (hits3C19 G s v c).1=hits3 G s v c := by
  simp only [hits3C19,countPC_value,(ofFnC_spec _).1,hits3,List.finRange]
  apply List.countP_congr
  intro u hu
  rw [hit3_value19, decide_eq_true_eq]

def hits3Budget19 (n N L e : Nat) : Nat := n*(hit3Budget19 n N L e+5)+n+5

theorem hits3_count19 {n N : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (hn : n≤N) :
    (hits3C19 G s v c).2≤hits3Budget19 n N s.length G.edges.length := by
  have h := countPC_bound (fun u => hit3C19 G s v c u) (ofFnC (fun u : Fin n => u)).1
    (hit3Budget19 n N s.length G.edges.length) (fun u _ => hit3_count19 G s v c u hn)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [hits3C19,hits3Budget19,(ofFnC_spec _).1,(ofFnC_spec _).2]
  omega

def binaryPath2C19 {n : Nat} (G : EGraph n) (s : State n) (v u x : Fin n) : Costed.Run Bool :=
  let t := ternaryC19 s u
  let b := binaryC19 s x
  let a := membershipC19 (v,x) G.edges
  let d := membershipC19 (x,u) G.edges
  (decide (u≠v) && t.1 && b.1 && a.1 && d.1,t.2+b.2+a.2+d.2+scalarCost .eq u.val v.val+100)

theorem binaryPath2_value19 {n : Nat} (G : EGraph n) (s : State n) (v u x : Fin n) :
    (binaryPath2C19 G s v u x).1=true ↔ BinaryPath G s v u x := by
  simp only [binaryPath2C19,Bool.and_eq_true,decide_eq_true_eq,ternary_value19,binary_value19,membership_value19,BinaryPath,EGraph.graph]
  tauto

def binaryPath2Budget19 (N L e : Nat) : Nat :=
  6*queryFee19 N*(L+1)+6*rulesProgram15.length+22000+2*queryFee19 N*(e+1)+eqBudget (N+3)+100

theorem binaryPath2_count19 {n N : Nat} (G : EGraph n) (s : State n) (v u x : Fin n) (hn : n≤N) :
    (binaryPath2C19 G s v u x).2≤binaryPath2Budget19 N s.length G.edges.length := by
  have t := ternary_count19 s u hn
  have b := binary_count19 s x hn
  have a := membership_count19 (v,x) G.edges hn (by omega : n≤N+3)
  have d := membership_count19 (x,u) G.edges hn (by omega : n≤N+3)
  have scalar := eq_scalar_bound u.val v.val (N+3) (by have:=u.isLt; omega) (by have:=v.isLt; omega)
  simp only [binaryPath2C19,binaryPath2Budget19]
  nlinarith

def servesTwoC19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) : Costed.Run Bool :=
  existsFinC19 (fun a =>
    let path := binaryPath2C19 G s v u a
    let color := membershipC19 (a,c) s
    (path.1 && color.1,path.2+color.2+3))

theorem servesTwo_value19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) :
    (servesTwoC19 G s v c u).1=true ↔ ∃a,BinaryPath G s v u a ∧ sem s a c := by
  simp only [servesTwoC19,existsFin_value19,Bool.and_eq_true,binaryPath2_value19,membership_value19,decide_eq_true_eq,sem]

def servesTwoBudget19 (n N L e : Nat) : Nat := n*(binaryPath2Budget19 N L e+queryFee19 N*(L+1)+5)+n+3

theorem servesTwo_count19 {n N : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) (hn : n≤N) :
    (servesTwoC19 G s v c u).2≤servesTwoBudget19 n N s.length G.edges.length := by
  apply existsFin_count19
  intro a
  have path := binaryPath2_count19 G s v u a hn
  have color := membership_count19 (a,c) s hn (by omega : 3≤N+3)
  dsimp only
  omega

-- Both disjuncts are computed and paid; there is no hidden existential oracle.
def servesC19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) : Costed.Run Bool :=
  let a := servesTwoC19 G s v c u
  let b := hit3C19 G s v c u
  (a.1 || b.1,a.2+b.2+3)

theorem serves_value19 {n : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) :
    (servesC19 G s v c u).1=decide (Collective.Serves G s v c u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [servesC19,Bool.or_eq_true,servesTwo_value19,hit3_value19,decide_eq_true_eq,Collective.Serves]

def servesBudget19 (n N L e : Nat) : Nat := servesTwoBudget19 n N L e+hit3Budget19 n N L e+3

theorem serves_count19 {n N : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n) (hn : n≤N) :
    (servesC19 G s v c u).2≤servesBudget19 n N s.length G.edges.length := by
  have a := servesTwo_count19 G s v c u hn
  have b := hit3_count19 G s v c u hn
  simp only [servesC19,servesBudget19]
  omega

theorem serves_polynomial19 {n N : Nat} (G : EGraph n) (s : State n) (v : Fin n) (c : Color) (u : Fin n)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    (servesC19 G s v c u).2≤1000000000000*(rulesProgram15.length+1)*(N+5)^12 := by
  have mono : servesBudget19 n N s.length G.edges.length≤servesBudget19 N N (3*N) (N*N) := by
    unfold servesBudget19 servesTwoBudget19 hit3Budget19 binaryPath2Budget19 binary3PathBudget19 favorableBudget19 exactTwoBudget19
    gcongr
  have poly : servesBudget19 N N (3*N) (N*N)≤1000000000000*(rulesProgram15.length+1)*(N+5)^12 := by
    unfold servesBudget19 servesTwoBudget19 hit3Budget19 binaryPath2Budget19 binary3PathBudget19 favorableBudget19 exactTwoBudget19 queryFee19 memFactor eqBudget
    generalize rulesProgram15.length=P
    ring_nf
    omega
  exact ((serves_count19 G s v c u hn).trans mono).trans poly

end SmallDiameterColoring.D3C65.Ordinary19
