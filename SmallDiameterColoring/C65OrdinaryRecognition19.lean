import SmallDiameterColoring.C65OrdinaryQueries19

namespace SmallDiameterColoring.D3C65.Ordinary19
open Exec D3 SIM14 SIM14.Propagation
set_option maxHeartbeats 1500000

def anyC19 (f : α → Costed.Run Bool) : List α → Costed.Run Bool
  | [] => (false,1)
  | x::xs => let a := f x
    if a.1 then (true,a.2+2) else let b := anyC19 f xs; (b.1,a.2+b.2+2)

theorem any_value19 (f : α → Costed.Run Bool) (xs : List α) :
    (anyC19 f xs).1=xs.any (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (f x).1 <;> simp [anyC19,h,ih]

theorem any_count19 (f : α → Costed.Run Bool) (xs : List α) (B : Nat)
    (bounded : ∀x∈xs,(f x).2≤B) : (anyC19 f xs).2≤xs.length*(B+2)+1 := by
  induction xs with
  | nil => simp [anyC19]
  | cons x xs ih =>
    have hx := bounded x (by simp)
    have tail := ih (by intro y hy; exact bounded y (by simp [hy]))
    simp only [anyC19]
    split <;> simp only [List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

def existsFinC19 {n : Nat} (f : Fin n → Costed.Run Bool) : Costed.Run Bool :=
  let vs := ofFnC (fun v : Fin n => v)
  let r := anyC19 f vs.1
  (r.1,vs.2+r.2+1)

theorem existsFin_value19 {n : Nat} (f : Fin n → Costed.Run Bool) :
    (existsFinC19 f).1=true ↔ ∃v,(f v).1=true := by
  simp only [existsFinC19,(ofFnC_spec _).1,any_value19,List.any_eq_true]
  constructor
  · rintro ⟨v,hv,hf⟩; exact ⟨v,hf⟩
  · rintro ⟨v,hf⟩; exact ⟨v,by simp [List.mem_ofFn],hf⟩

theorem existsFin_count19 {n : Nat} (f : Fin n → Costed.Run Bool) (B : Nat)
    (bounded : ∀v,(f v).2≤B) : (existsFinC19 f).2≤n*(B+2)+n+3 := by
  have h := any_count19 f (ofFnC (fun v : Fin n => v)).1 B (fun v _ => bounded v)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [existsFinC19,(ofFnC_spec _).1,(ofFnC_spec _).2]
  omega

def edgeTripleC19 {n : Nat} (G : EGraph n) (v z u x : Fin n) : Costed.Run Bool :=
  let a := membershipC19 (v,x) G.edges
  let b := membershipC19 (z,x) G.edges
  let c := membershipC19 (x,u) G.edges
  (a.1 && b.1 && c.1,a.2+b.2+c.2+10)

theorem edgeTriple_value19 {n : Nat} (G : EGraph n) (v z u x : Fin n) :
    (edgeTripleC19 G v z u x).1=true ↔ G.graph.Adj v x ∧ G.graph.Adj z x ∧ G.graph.Adj x u := by
  simp only [edgeTripleC19,membership_value19,Bool.and_eq_true,decide_eq_true_eq,EGraph.graph]
  tauto

def edgeTripleBudget19 (N e : Nat) : Nat := 3*queryFee19 N*(e+1)+10

theorem edgeTriple_count19 {n N : Nat} (G : EGraph n) (v z u x : Fin n) (hn : n≤N) :
    (edgeTripleC19 G v z u x).2≤edgeTripleBudget19 N G.edges.length := by
  have a := membership_count19 (v,x) G.edges hn (by omega : n≤N+3)
  have b := membership_count19 (z,x) G.edges hn (by omega : n≤N+3)
  have c := membership_count19 (x,u) G.edges hn (by omega : n≤N+3)
  simp only [edgeTripleC19,edgeTripleBudget19]
  nlinarith

def b4DestinationC19 {n : Nat} (G : EGraph n) (s : State n) (v z u : Fin n) : Costed.Run Bool :=
  let t := ternaryC19 s u
  let r := existsFinC19 (fun x => edgeTripleC19 G v z u x)
  (t.1 && r.1,t.2+r.2+3)

theorem b4Destination_value19 {n : Nat} (G : EGraph n) (s : State n) (v z u : Fin n) :
    (b4DestinationC19 G s v z u).1=decide (B4Destination G s v z u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [b4DestinationC19,Bool.and_eq_true,ternary_value19,decide_eq_true_eq,
    existsFin_value19,edgeTriple_value19,B4Destination]

def b4DestinationBudget19 (n N L e : Nat) : Nat :=
  3*queryFee19 N*(L+1)+3*rulesProgram15.length+2000+n*(edgeTripleBudget19 N e+2)+n+6

theorem b4Destination_count19 {n N : Nat} (G : EGraph n) (s : State n) (v z u : Fin n) (hn : n≤N) :
    (b4DestinationC19 G s v z u).2≤b4DestinationBudget19 n N s.length G.edges.length := by
  have ht := ternary_count19 s u hn
  have hr := existsFin_count19 (fun x => edgeTripleC19 G v z u x) _ (fun x => edgeTriple_count19 G v z u x hn)
  simp only [b4DestinationC19,b4DestinationBudget19]
  omega

def b4CountC19 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n) : Costed.Run Nat :=
  let vs := ofFnC (fun u : Fin n => u)
  let r := countPC (fun u => b4DestinationC19 G s v z u) vs.1
  (r.1,vs.2+r.2+1)

theorem b4Count_value19 {n : Nat} (G : EGraph n) (s : State n) (v z : Fin n) :
    (b4CountC19 G s v z).1=b4Count G s v z := by
  simp only [b4CountC19,countPC_value,(ofFnC_spec _).1,b4Destination_value19,b4Count,List.finRange]

def b4CountBudget19 (n N L e : Nat) : Nat := n*(b4DestinationBudget19 n N L e+5)+n+5

theorem b4Count_count19 {n N : Nat} (G : EGraph n) (s : State n) (v z : Fin n) (hn : n≤N) :
    (b4CountC19 G s v z).2≤b4CountBudget19 n N s.length G.edges.length := by
  have h := countPC_bound (fun u => b4DestinationC19 G s v z u) (ofFnC (fun u : Fin n => u)).1
    (b4DestinationBudget19 n N s.length G.edges.length) (fun u _ => b4Destination_count19 G s v z u hn)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [b4CountC19,b4CountBudget19,(ofFnC_spec _).1,(ofFnC_spec _).2]
  omega

theorem b4Count_polynomial19 {n N : Nat} (G : EGraph n) (s : State n) (v z : Fin n)
    (hn : n≤N) (hs : s.length≤3*N) (he : G.edges.length≤N*N) :
    (b4CountC19 G s v z).2≤1000000000*(rulesProgram15.length+1)*(N+5)^9 := by
  have mono : b4CountBudget19 n N s.length G.edges.length≤b4CountBudget19 N N (3*N) (N*N) := by
    unfold b4CountBudget19 b4DestinationBudget19 edgeTripleBudget19
    gcongr
  have poly : b4CountBudget19 N N (3*N) (N*N)≤1000000000*(rulesProgram15.length+1)*(N+5)^9 := by
    unfold b4CountBudget19 b4DestinationBudget19 edgeTripleBudget19 queryFee19 memFactor eqBudget
    generalize rulesProgram15.length=P
    ring_nf
    omega
  exact ((b4Count_count19 G s v z hn).trans mono).trans poly

end SmallDiameterColoring.D3C65.Ordinary19
