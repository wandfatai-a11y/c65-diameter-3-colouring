import SmallDiameterColoring.C65SamplingQueries19
import SmallDiameterColoring.D2Catalog15

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14 SIM14.Arithmetic SIM14.D2Program15
open SmallDiameterColoring.C65.Geometry17
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Range materialization reuses a closed procedure with its proved arithmetic-RAM execution. -/
def rangeFin19 (n : Nat) : Costed.Run (List (Fin n)) :=
  (List.finRange n,rangeTime d2Program15 n)

theorem range_fin_execution19 (n : Nat) : Eval d2Program15 [.nat n] rangeBody
    (listVal (((rangeFin19 n).1.map Fin.val).map Value.nat)) (rangeFin19 n).2 := by
  simpa only [rangeFin19,List.map_coe_finRange] using range_body_execution d2Program15 rfl rfl n

def rangeBudget19 (n : Nat) : Nat := (n+1)^2*(3*167+50+2*scalarCeiling n)

theorem range_bound19 (n : Nat) : (rangeFin19 n).2≤rangeBudget19 n := rangeTime_bound d2Program15 n

def allPairs19 (n : Nat) : Costed.Run (List (Fin n × Fin n)) :=
  let vs := rangeFin19 n
  let pairs := Costed.flatMapM (fun u => Costed.mapM (fun v => ((u,v),1)) vs.1) vs.1
  (pairs.1,vs.2+pairs.2+1)

theorem all_pairs_value19 (n : Nat) : (allPairs19 n).1=allPairs n := by
  simp only [allPairs19,Costed.flatMapM_value,Costed.mapM_value,rangeFin19,allPairs,List.product]

def pairsBudget19 (n : Nat) : Nat := rangeBudget19 n+n*(5*n+4)+2

theorem all_pairs_bound19 (n : Nat) : (allPairs19 n).2≤pairsBudget19 n := by
  have row : ∀u:Fin n,(Costed.mapM (fun v:Fin n => ((u,v),1)) (List.finRange n)).2≤4*n+1 := by
    intro u
    simpa only [List.length_finRange,Nat.mul_comm] using
      Costed.mapM_bound (fun v:Fin n => ((u,v),1)) (List.finRange n) 1 (by intros; exact le_refl _)
  have both := Costed.flatMapM_bound (fun u:Fin n => Costed.mapM (fun v:Fin n => ((u,v),1)) (List.finRange n))
    (List.finRange n) (4*n+1) n (by
      intro u hu
      exact ⟨row u,by simp only [Costed.mapM_value,List.length_map,List.length_finRange]; exact le_refl _⟩)
  have range := range_bound19 n
  unfold rangeFin19 at range
  simp only [List.length_finRange] at both
  unfold allPairs19 rangeFin19 pairsBudget19
  dsimp only
  nlinarith

def edge19 {n : Nat} (G : EGraph n) (u v : Fin n) : Costed.Run Bool := pairMem19 (u,v) G.edges
def edgeBudget19 (n e : Nat) : Nat := e*(pairFee19 n n+2)+1

theorem edge_value19 {n : Nat} (G : EGraph n) (u v : Fin n) :
    (edge19 G u v).1=decide (G.graph.Adj u v) := pair_mem_value19 _ _
theorem edge_bound19 {n : Nat} (G : EGraph n) (u v : Fin n) :
    (edge19 G u v).2≤edgeBudget19 n G.edges.length := pair_mem_bound19 _ _

def degree19 {n : Nat} (G : EGraph n) (s : State n) (u : Fin n) : Costed.Run Nat :=
  let vs := rangeFin19 n
  let live := Costed.filterM (fun v => let e := edge19 G u v; let t := ternary19 s v
    (e.1 && t.1,e.2+t.2+1)) vs.1
  let count := length19 live.1
  (count.1,vs.2+live.2+count.2+1)

theorem degree_value19 {n : Nat} (G : EGraph n) (s : State n) (u : Fin n) :
    (degree19 G s u).1=degreeU G s u := by
  simp only [degree19,length_value19,Costed.filterM_value,edge_value19,ternary_value19,rangeFin19,
    degreeU,List.countP_eq_length_filter,Bool.decide_and]

def degreeBudget19 (n L e : Nat) : Nat := rangeBudget19 n+
  n*(edgeBudget19 n e+ternaryBudget19 n L+5)+n*(bitTariff19 (n+2)+6)+3

theorem degree_bound19 {n : Nat} (G : EGraph n) (s : State n) (u : Fin n) :
    (degree19 G s u).2≤degreeBudget19 n s.length G.edges.length := by
  have scan := Costed.filterM_bound (fun v:Fin n => let e:=edge19 G u v; let t:=ternary19 s v
      (e.1 && t.1,e.2+t.2+1)) (List.finRange n)
    (edgeBudget19 n G.edges.length+ternaryBudget19 n s.length+1) (by
      intro v hv
      have a:=edge_bound19 G u v
      have b:=ternary_bound19 s v
      dsimp only
      omega)
  have length : (Costed.filterM (fun v:Fin n => let e:=edge19 G u v; let t:=ternary19 s v
      (e.1 && t.1,e.2+t.2+1)) (List.finRange n)).1.length≤n := by
    rw [Costed.filterM_value]
    exact (List.length_filter_le _ _).trans (by simp)
  have count := length_bound19 _ n length
  have count' := count.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ length) 1)
  have range := range_bound19 n
  unfold rangeFin19 at range
  simp only [List.length_finRange] at scan
  dsimp only at scan count count'
  unfold degree19 rangeFin19 degreeBudget19
  dsimp only
  nlinarith

def interior19 {n : Nat} (G : EGraph n) (s : State n) (e ab : Fin n × Fin n) : Costed.Run Bool :=
  let a := ternary19 s ab.1
  let b := ternary19 s ab.2
  let x := edge19 G e.1 ab.1
  let y := edge19 G ab.1 ab.2
  let z := edge19 G ab.2 e.2
  (a.1 && b.1 && x.1 && y.1 && z.1,a.2+b.2+x.2+y.2+z.2+5)

theorem interior_value19 {n : Nat} (G : EGraph n) (s : State n) (e ab : Fin n × Fin n) :
    (interior19 G s e ab).1=interiorOK G s e ab := by
  apply Bool.eq_iff_iff.mpr
  simp only [interior19,ternary_value19,edge_value19,interiorOK,Bool.and_eq_true,decide_eq_true_eq]
  tauto

def interiorBudget19 (n L e : Nat) : Nat := 2*ternaryBudget19 n L+3*edgeBudget19 n e+5

theorem interior_bound19 {n : Nat} (G : EGraph n) (s : State n) (e ab : Fin n × Fin n) :
    (interior19 G s e ab).2≤ interiorBudget19 n s.length G.edges.length := by
  have a:=ternary_bound19 s ab.1
  have b:=ternary_bound19 s ab.2
  have x:=edge_bound19 G e.1 ab.1
  have y:=edge_bound19 G ab.1 ab.2
  have z:=edge_bound19 G ab.2 e.2
  unfold interior19 interiorBudget19
  dsimp only
  omega

def radius19 {n : Nat} (G : EGraph n) (s : State n) (v u : Fin n) : Costed.Run Bool :=
  let vs := rangeFin19 n
  let found := any19 (fun x => let t:=ternary19 s x; let a:=edge19 G v x; let b:=edge19 G x u
    (t.1 && a.1 && b.1,t.2+a.2+b.2+3)) vs.1
  let eq := eq19 u.val v.val
  let edge := edge19 G v u
  (eq.1 || edge.1 || found.1,vs.2+eq.2+edge.2+found.2+3)

theorem radius_value19 {n : Nat} (G : EGraph n) (s : State n) (v u : Fin n) :
    (radius19 G s v u).1=decide (RadiusTwo G s v u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [radius19,any_value19,ternary_value19,edge_value19,eq19,rangeFin19,RadiusTwo,
    Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
  simp [List.mem_ofFn,Fin.ext_iff]
  tauto

def radiusBudget19 (n L e : Nat) : Nat := rangeBudget19 n+bitTariff19 (indexBits19 n n)+
  edgeBudget19 n e+n*(ternaryBudget19 n L+2*edgeBudget19 n e+5)+8

theorem radius_bound19 {n : Nat} (G : EGraph n) (s : State n) (v u : Fin n) :
    (radius19 G s v u).2≤radiusBudget19 n s.length G.edges.length := by
  have scan := any_bound19 (fun x:Fin n => let t:=ternary19 s x; let a:=edge19 G v x; let b:=edge19 G x u
      (t.1 && a.1 && b.1,t.2+a.2+b.2+3)) (List.finRange n)
    (ternaryBudget19 n s.length+2*edgeBudget19 n G.edges.length+3) (by
      intro x hx
      have t:=ternary_bound19 s x
      have a:=edge_bound19 G v x
      have b:=edge_bound19 G x u
      dsimp only
      omega)
  have su : u.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=u.isLt; unfold indexBits19; omega)
  have sv : v.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=v.isLt; unfold indexBits19; omega)
  have eq := eq_bound19 su sv (by unfold indexBits19; omega)
  have edge := edge_bound19 G v u
  have range := range_bound19 n
  unfold rangeFin19 at range
  simp only [List.length_finRange] at scan
  try dsimp only at scan
  unfold radius19 rangeFin19 radiusBudget19
  dsimp only
  nlinarith

def exactThree19 {n : Nat} (G : EGraph n) (s : State n) (v u : Fin n) : Costed.Run Bool :=
  let radius := radius19 G s v u
  let pairs := allPairs19 n
  let found := any19 (interior19 G s (v,u)) pairs.1
  (!radius.1 && found.1,radius.2+pairs.2+found.2+2)

theorem exact_three_value19 {n : Nat} (G : EGraph n) (s : State n) (v u : Fin n) :
    (exactThree19 G s v u).1=decide (ExactThreeH G s v u) := by
  apply Bool.eq_iff_iff.mpr
  simp [exactThree19,radius_value19,any_value19,all_pairs_value19,interior_value19,interiorOK,
    ExactThreeH,allPairs,List.mem_product,List.mem_ofFn,Prod.exists]

def exactBudget19 (n L e : Nat) : Nat := radiusBudget19 n L e+pairsBudget19 n+
  n*n*(interiorBudget19 n L e+2)+3

theorem exact_three_bound19 {n : Nat} (G : EGraph n) (s : State n) (v u : Fin n) :
    (exactThree19 G s v u).2≤exactBudget19 n s.length G.edges.length := by
  have scan := any_bound19 (interior19 G s (v,u)) (allPairs19 n).1
    (interiorBudget19 n s.length G.edges.length) (by intro ab hab; exact interior_bound19 G s (v,u) ab)
  rw [all_pairs_value19,allPairs_length] at scan
  have radius:=radius_bound19 G s v u
  have pairs:=all_pairs_bound19 n
  unfold exactThree19 exactBudget19
  dsimp only
  rw [all_pairs_value19]
  omega

def canonicalTest19 {n : Nat} (G : EGraph n) (s : State n) (e : Fin n × Fin n) : Costed.Run Bool :=
  let a := ternary19 s e.1
  let b := ternary19 s e.2
  let order := lt19 e.1.val e.2.val
  let path := exactThree19 G s e.1 e.2
  (a.1 && b.1 && order.1 && path.1,a.2+b.2+order.2+path.2+4)

theorem canonical_test_value19 {n : Nat} (G : EGraph n) (s : State n) (e : Fin n × Fin n) :
    (canonicalTest19 G s e).1=decide
      (Ternary s e.1 ∧ Ternary s e.2 ∧ e.1<e.2 ∧ ExactThreeH G s e.1 e.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [canonicalTest19,ternary_value19,lt_value19,exact_three_value19,Bool.and_eq_true,decide_eq_true_eq]
  tauto

def testBudget19 (n L e : Nat) : Nat := 2*ternaryBudget19 n L+
  bitTariff19 (indexBits19 n n)+exactBudget19 n L e+8

theorem canonical_test_bound19 {n : Nat} (G : EGraph n) (s : State n) (e : Fin n × Fin n) :
    (canonicalTest19 G s e).2≤testBudget19 n s.length G.edges.length := by
  have a:=ternary_bound19 s e.1
  have b:=ternary_bound19 s e.2
  have path:=exact_three_bound19 G s e.1 e.2
  have sa : e.1.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=e.1.isLt; unfold indexBits19; omega)
  have sb : e.2.val.size≤ indexBits19 n n := (size_linear19 _).trans (by have:=e.2.isLt; unfold indexBits19; omega)
  have order := lt_bound19 sa sb (by unfold indexBits19; omega)
  unfold canonicalTest19 testBudget19
  dsimp only
  omega

def canonical19 {n : Nat} (G : EGraph n) (s : State n) : Costed.Run (List (Fin n × Fin n)) :=
  let pairs := allPairs19 n
  let kept := Costed.filterM (canonicalTest19 G s) pairs.1
  (kept.1,pairs.2+kept.2+1)

theorem canonical_value19 {n : Nat} (G : EGraph n) (s : State n) :
    (canonical19 G s).1=canonicalPairs G s := by
  simp only [canonical19,Costed.filterM_value,canonical_test_value19,all_pairs_value19,canonicalPairs]

def canonicalBudget19 (n L e : Nat) : Nat := pairsBudget19 n+n*n*(testBudget19 n L e+4)+2

theorem canonical_bound19 {n : Nat} (G : EGraph n) (s : State n) :
    (canonical19 G s).2≤canonicalBudget19 n s.length G.edges.length := by
  have scan:=Costed.filterM_bound (canonicalTest19 G s) (allPairs19 n).1
    (testBudget19 n s.length G.edges.length) (by intro e he; exact canonical_test_bound19 G s e)
  rw [all_pairs_value19,allPairs_length] at scan
  have pairs:=all_pairs_bound19 n
  unfold canonical19 canonicalBudget19
  dsimp only
  rw [all_pairs_value19]
  omega

def rawChoice19 {n : Nat} (G : EGraph n) (s : State n) (e : Fin n × Fin n) : Costed.Run (Route n) :=
  let pairs := allPairs19 n
  let found := findPC (interior19 G s e) pairs.1
  let ab := found.1.getD e
  (⟨e.1,ab.1,ab.2,e.2⟩,pairs.2+found.2+5)

theorem raw_choice_value19 {n : Nat} (G : EGraph n) (s : State n) (e : Fin n × Fin n) :
    (rawChoice19 G s e).1=rawChoice G s e := by
  simp only [rawChoice19,findPC_value,interior_value19,all_pairs_value19,rawChoice]

def rawBudget19 (n L e : Nat) : Nat := pairsBudget19 n+n*n*(interiorBudget19 n L e+3)+6

theorem raw_choice_bound19 {n : Nat} (G : EGraph n) (s : State n) (e : Fin n × Fin n) :
    (rawChoice19 G s e).2≤rawBudget19 n s.length G.edges.length := by
  have scan:=findPC_bound (interior19 G s e) (allPairs19 n).1
    (interiorBudget19 n s.length G.edges.length) (by intro ab hab; exact interior_bound19 G s e ab)
  rw [all_pairs_value19,allPairs_length] at scan
  have pairs:=all_pairs_bound19 n
  unfold rawChoice19 rawBudget19
  dsimp only
  rw [all_pairs_value19]
  omega

def oriented19 {n : Nat} (G : EGraph n) (s : State n) (e : Fin n × Fin n) : Costed.Run (Route n) :=
  let raw := rawChoice19 G s e
  let b := degree19 G s raw.1.b
  let a := degree19 G s raw.1.a
  let order := le19 b.1 a.1
  (if order.1 then raw.1 else reverse raw.1,raw.2+b.2+a.2+order.2+5)

theorem oriented_value19 {n : Nat} (G : EGraph n) (s : State n) (e : Fin n × Fin n) :
    (oriented19 G s e).1=orientedChoice G s e := by
  simp [oriented19,degree_value19,le19,raw_choice_value19,orientedChoice,orient]

def orientedBudget19 (n L e : Nat) : Nat := rawBudget19 n L e+2*degreeBudget19 n L e+
  bitTariff19 (indexBits19 n n)+9

theorem oriented_bound19 {n : Nat} (G : EGraph n) (s : State n) (e : Fin n × Fin n) :
    (oriented19 G s e).2≤orientedBudget19 n s.length G.edges.length := by
  let r := (rawChoice19 G s e).1
  have raw:=raw_choice_bound19 G s e
  have a:=degree_bound19 G s r.a
  have b:=degree_bound19 G s r.b
  have sa : (degree19 G s r.a).1.size≤ indexBits19 n n := by
    rw [degree_value19]
    exact (size_linear19 _).trans (by have:=IntegerWeights18.degree_bound18 G s r.a; unfold indexBits19; omega)
  have sb : (degree19 G s r.b).1.size≤ indexBits19 n n := by
    rw [degree_value19]
    exact (size_linear19 _).trans (by have:=IntegerWeights18.degree_bound18 G s r.b; unfold indexBits19; omega)
  have order:=le_bound19 sb sa (by unfold indexBits19; omega)
  change (rawChoice19 G s e).2+(degree19 G s r.b).2+(degree19 G s r.a).2+
    (le19 (degree19 G s r.b).1 (degree19 G s r.a).1).2+5≤_
  unfold orientedBudget19
  omega

def selectedPaths19 {n : Nat} (G : EGraph n) (s : State n) : Costed.Run (List (Route n)) :=
  let endpoints := canonical19 G s
  let paths := Costed.mapM (oriented19 G s) endpoints.1
  (paths.1,endpoints.2+paths.2+1)

theorem selected_paths_value19 {n : Nat} (G : EGraph n) (s : State n) :
    (selectedPaths19 G s).1=selectedPaths G s := by
  simp only [selectedPaths19,Costed.mapM_value,oriented_value19,canonical_value19,selectedPaths]

def pathsBudget19 (n L e : Nat) : Nat := canonicalBudget19 n L e+n*n*(orientedBudget19 n L e+3)+2

theorem selected_paths_bound19 {n : Nat} (G : EGraph n) (s : State n) :
    (selectedPaths19 G s).2≤pathsBudget19 n s.length G.edges.length := by
  have count : (canonical19 G s).1.length≤n*n := by
    rw [canonical_value19]
    exact (List.length_filter_le _ _).trans (allPairs_length n).le
  have scan:=Costed.mapM_bound (oriented19 G s) (canonical19 G s).1
    (orientedBudget19 n s.length G.edges.length) (by intro e he; exact oriented_bound19 G s e)
  have scan' := scan.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) 1)
  have canonical:=canonical_bound19 G s
  unfold selectedPaths19 pathsBudget19
  dsimp only
  omega

end SmallDiameterColoring.D3C65.SamplingCost19
