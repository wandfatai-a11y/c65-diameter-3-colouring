import SmallDiameterColoring.SATFullSolverCost

namespace SmallDiameterColoring
namespace TwoSAT

def viewC {n : Nat} (s : Exec.State n) (v : Fin n) : Costed.Run Domain :=
  let a := Exec.memC (v,(0 : Color)) s
  let b := Exec.memC (v,(1 : Color)) s
  let c := Exec.memC (v,(2 : Color)) s
  (if a.1 then
    if b.1 then .pair 0 1 (by decide)
    else if c.1 then .pair 0 2 (by decide) else .single 0
   else if b.1 then
    if c.1 then .pair 1 2 (by decide) else .single 1
   else if c.1 then .single 2 else .empty,a.2+b.2+c.2+6)

theorem viewC_spec {n : Nat} (s : Exec.State n) (v : Fin n) :
    (viewC s v).1 = view s v ∧ (viewC s v).2 ≤ 3*s.length+9 := by
  constructor
  · simp only [viewC,Exec.memC_result,view,Exec.sem,decide_eq_true_eq]
  · have h0 := Exec.memC_bound (v,(0 : Color)) s
    have h1 := Exec.memC_bound (v,(1 : Color)) s
    have h2 := Exec.memC_bound (v,(2 : Color)) s
    simp only [viewC]
    omega

def avoidC {n : Nat} : Domain → Fin n → Color → Costed.Run (Atom n)
  | .empty,_,_ => (.constant false,1)
  | .single k,_,c => (.constant (decide (k≠c)),2)
  | .pair x y _,v,c =>
    (if c=x then .literal v true else if c=y then .literal v false else .constant true,6)

theorem avoidC_spec {n : Nat} (d : Domain) (v : Fin n) (c : Color) :
    (avoidC d v c).1 = avoid d v c ∧ (avoidC d v c).2 ≤ 6 := by
  cases d <;> simp [avoidC,avoid]

def vertexClauseC {n : Nat} (s : Exec.State n) (v : Fin n) : Costed.Run (Clause n) :=
  let d := viewC s v
  ((.constant (nonempty d.1),.constant false),d.2+3)

def edgeClausesC {n : Nat} (s : Exec.State n) (edge : Fin n × Fin n) : Costed.Run (Formula n) :=
  let a := viewC s edge.1
  let b := viewC s edge.2
  let colors := Exec.ofFnC (fun c : Color => c)
  let clauses := Costed.mapM (fun c =>
    let x := avoidC a.1 edge.1 c
    let y := avoidC b.1 edge.2 c
    ((x.1,y.1),x.2+y.2+1)) colors.1
  (clauses.1,a.2+b.2+colors.2+clauses.2+2)

theorem edgeClausesC_spec {n : Nat} (s : Exec.State n) (edge : Fin n × Fin n) :
    (edgeClausesC s edge).1 = (List.finRange 3).map
      (fun c => (avoid (view s edge.1) edge.1 c,avoid (view s edge.2) edge.2 c)) ∧
    (edgeClausesC s edge).2 ≤ 6*s.length+100 := by
  constructor
  · simp only [edgeClausesC,Costed.mapM_value,(Exec.ofFnC_spec _).1,(avoidC_spec _ _ _).1,(viewC_spec _ _).1]
    rfl
  · have ha := (viewC_spec s edge.1).2
    have hb := (viewC_spec s edge.2).2
    have hm := Costed.mapM_bound (fun c =>
      let x := avoidC (viewC s edge.1).1 edge.1 c
      let y := avoidC (viewC s edge.2).1 edge.2 c
      ((x.1,y.1),x.2+y.2+1)) (Exec.ofFnC (fun c : Color => c)).1 13 (by
        intro c hc
        have h1 := (avoidC_spec (viewC s edge.1).1 edge.1 c).2
        have h2 := (avoidC_spec (viewC s edge.2).1 edge.2 c).2
        dsimp only
        omega)
    simp only [(Exec.ofFnC_spec _).1,List.length_ofFn] at hm
    simp only [edgeClausesC,(Exec.ofFnC_spec _).2,(Exec.ofFnC_spec _).1]
    omega

def reduceC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : Costed.Run (Formula n) :=
  let vertices := Exec.ofFnC (fun v : Fin n => v)
  let vs := Costed.mapM (vertexClauseC s) vertices.1
  let es := Costed.flatMapM (edgeClausesC s) g.edges
  let result := Exec.appendC vs.1 es.1
  (result.1,vertices.2+vs.2+es.2+result.2+3)

theorem reduceC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    (reduceC g s).1 = reduce g (view s) := by
  simp only [reduceC,(Exec.appendC_spec _ _).1,Costed.mapM_value,Costed.flatMapM_value,
    (edgeClausesC_spec _ _).1,(Exec.ofFnC_spec _).1,vertexClauseC,(viewC_spec _ _).1,reduce]
  rfl

theorem reduceC_bound {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    (reduceC g s).2 ≤ (n+g.edges.length+1)*(6*s.length+120) := by
  have hv := Costed.mapM_bound (vertexClauseC s) (List.finRange n) (3*s.length+12) (by
    intro v hv
    have hh := (viewC_spec s v).2
    simp only [vertexClauseC]
    omega)
  have he := Costed.flatMapM_bound (edgeClausesC s) g.edges (6*s.length+100) 3 (by
    intro edge he
    have hh := edgeClausesC_spec s edge
    refine ⟨hh.2,?_⟩
    rw [hh.1,List.length_map,List.length_finRange])
  rw [List.length_finRange] at hv
  simp only [List.finRange] at hv
  simp only [reduceC,(Exec.ofFnC_spec _).1,(Exec.ofFnC_spec _).2,
    (Exec.appendC_spec _ _).2,Costed.mapM_value,List.length_map,List.length_ofFn]
  nlinarith

abbrev ColoringC (n : Nat) := Fin n → Costed.Run Color
def eraseColoring {n : Nat} (f : ColoringC n) : Coloring n := fun v => (f v).1

def terminalFullC {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) : Costed.Run (Option (ColoringC n)) :=
  let reduced := reduceC g s
  let answer := solveFullC n reduced.1
  (answer.1.map (fun a v =>
    let d := viewC s v
    let q := a v
    (decode d.1 q.1,d.2+q.2+3)),reduced.2+answer.2+3)

theorem terminalFullC_value {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) :
    (terminalFullC g s).1.map eraseColoring = terminal g s := by
  have hs := solveFullC_value n (reduce g (view s))
  simp only [terminalFullC,reduceC_value,terminal]
  cases ha : (solveFullC n (reduce g (view s))).1 with
  | none =>
    simp only [ha,Option.map_none] at hs ⊢
    rw [← hs]
    rfl
  | some a =>
    simp only [ha,Option.map_some] at hs ⊢
    rw [← hs]
    simp only [Option.map]
    congr 1
    funext v
    simp only [eraseColoring,eraseAssignment,(viewC_spec _ _).1]

theorem terminalFullC_query {n : Nat} (g : Exec.EGraph n) (s : Exec.State n) (f : ColoringC n)
    (h : (terminalFullC g s).1 = some f) : ∀ v, (f v).2 ≤ 3*s.length+n+13 := by
  simp only [terminalFullC] at h
  cases ha : (solveFullC n (reduceC g s).1).1 with
  | none => simp only [ha,Option.map_none] at h; exact Option.noConfusion h
  | some a =>
    simp only [ha,Option.map] at h
    have he := Option.some.inj h
    subst f
    intro v
    have hd := (viewC_spec s v).2
    have hq := solveFullC_query n _ a ha v
    dsimp only
    omega

def terminalBudget (n : Nat) : Nat := (n+n*n+1)*(18*n+120)+(n+1)*fullStage n (widthBound n)+3

theorem terminalFullC_polynomial {n : Nat} (g : Exec.EGraph n) (s : Exec.State n)
    (hs : s.length ≤ 3*n) (he : g.edges.length ≤ n*n) :
    (terminalFullC g s).2 ≤ terminalBudget n := by
  have hr := reduceC_bound g s
  have hformula : (reduceC g s).1.length ≤ widthBound n := by
    rw [reduceC_value,reduce_length]
    unfold widthBound
    nlinarith
  have hsolver := solveFullC_polynomial n (reduceC g s).1 hformula
  have hp := Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_left he n) 1)
    (show 6*s.length+120 ≤ 18*n+120 by omega)
  simp only [terminalFullC,terminalBudget]
  omega

def materializeC {n : Nat} (f : ColoringC n) : Costed.Run (List Color) :=
  let vertices := Exec.ofFnC (fun v : Fin n => v)
  let output := Costed.mapM f vertices.1
  (output.1,vertices.2+output.2+1)

theorem materializeC_spec {n : Nat} (f : ColoringC n) (Q : Nat) (hq : ∀ v, (f v).2 ≤ Q) :
    (materializeC f).1 = (List.finRange n).map (eraseColoring f) ∧
      (materializeC f).2 ≤ n*(Q+4)+3 := by
  constructor
  · simp only [materializeC,Costed.mapM_value,(Exec.ofFnC_spec _).1,eraseColoring]
    rfl
  · have hm := Costed.mapM_bound f (List.finRange n) Q (by intro v hv; exact hq v)
    rw [List.length_finRange] at hm
    simp only [List.finRange] at hm
    simp only [materializeC,(Exec.ofFnC_spec _).1,(Exec.ofFnC_spec _).2]
    nlinarith

end TwoSAT
end SmallDiameterColoring
