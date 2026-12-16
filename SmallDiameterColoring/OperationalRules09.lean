import SmallDiameterColoring.CandidatePipelineCost
import SmallDiameterColoring.SearchBranches

namespace SmallDiameterColoring
namespace Exec

def countPC (f : α → Costed.Run Bool) (xs : List α) : Costed.Run Nat :=
  let q := Costed.filterM f xs
  let r := Costed.lengthC q.1
  (r.1,q.2+r.2+1)

theorem countPC_value (f : α → Costed.Run Bool) (xs : List α) :
    (countPC f xs).1=xs.countP (fun x => (f x).1) := by
  simp only [countPC,Costed.lengthC_spec,Costed.filterM_value,List.countP_eq_length_filter]

theorem countPC_bound (f : α → Costed.Run Bool) (xs : List α) (B : Nat)
    (hf : ∀ x ∈ xs, (f x).2 ≤ B) : (countPC f xs).2 ≤ xs.length*(B+5)+3 := by
  have h := Costed.filterM_bound f xs B hf
  have hl : (Costed.filterM f xs).1.length ≤ xs.length := by
    rw [Costed.filterM_value]; exact List.length_filter_le _ _
  simp only [countPC,Costed.lengthC_spec]
  nlinarith

def findPC (f : α → Costed.Run Bool) (xs : List α) : Costed.Run (Option α) :=
  Costed.findSomeM (fun x => let p := f x; (if p.1 then some x else none,p.2+1)) xs

theorem findPC_value (f : α → Costed.Run Bool) (xs : List α) :
    (findPC f xs).1=xs.find? (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [findPC,Costed.findSomeM,List.find?_cons] at ih ⊢
    cases h : (f x).1 <;> simp [h,ih]

theorem findPC_bound (f : α → Costed.Run Bool) (xs : List α) (B : Nat)
    (hf : ∀ x ∈ xs, (f x).2 ≤ B) : (findPC f xs).2 ≤ xs.length*(B+3)+1 := by
  exact Costed.findSomeM_bound _ xs (B+1) (by
    intro x hx; have h := hf x hx; dsimp only; omega)

def degreeUC {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) : Costed.Run Nat :=
  let vs := ofFnC (fun v : Fin n => v)
  let r := countPC (fun v => let t := ternaryC s v; let e := memC (u,v) g.edges
    (e.1 && t.1,e.2+t.2+1)) vs.1
  (r.1,vs.2+r.2+1)

theorem degreeUC_value {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) :
    (degreeUC g s u).1=degreeU g s u := by
  simp only [degreeUC,countPC_value,(ofFnC_spec _).1,ternaryC_result,memC_result,degreeU,List.finRange]
  apply List.countP_congr
  intro v hv
  simp [EGraph.graph]

def degreeBudget (n m e : Nat) := n*(3*m+e+13)+n+5

theorem degreeUC_bound {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) :
    (degreeUC g s u).2 ≤ degreeBudget n s.length g.edges.length := by
  have h := countPC_bound (fun v => let t := ternaryC s v; let e := memC (u,v) g.edges
    (e.1 && t.1,e.2+t.2+1)) (ofFnC (fun v : Fin n => v)).1 (3*s.length+g.edges.length+8) (by
      intro v hv
      have ht := ternaryC_bound s v
      have he := memC_bound (u,v) g.edges
      dsimp only; omega)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [degreeUC,(ofFnC_spec _).2,(ofFnC_spec _).1,degreeBudget]
  try dsimp only at *
  nlinarith

def findB1C {n : Nat} (g : EGraph n) (s : State n) (D : Nat) : Costed.Run (Option (Fin n)) :=
  let vs := ofFnC (fun v : Fin n => v)
  let r := findPC (fun v => let d := degreeUC g s v; (decide (D≤d.1),d.2+1)) vs.1
  (r.1,vs.2+r.2+1)

theorem findB1C_value {n : Nat} (g : EGraph n) (s : State n) (D : Nat) :
    (findB1C g s D).1=Sampling.findB1 g s D := by
  simp only [findB1C,findPC_value,degreeUC_value,(ofFnC_spec _).1,Sampling.findB1,List.finRange]

theorem findB1C_bound {n : Nat} (g : EGraph n) (s : State n) (D : Nat) :
    (findB1C g s D).2 ≤ n*(degreeBudget n s.length g.edges.length+4)+n+3 := by
  have h := findPC_bound (fun v => let d := degreeUC g s v; (decide (D≤d.1),d.2+1))
    (ofFnC (fun v : Fin n => v)).1 (degreeBudget n s.length g.edges.length+1) (by
      intro v hv; have hd := degreeUC_bound g s v; dsimp only; omega)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [findB1C,(ofFnC_spec _).1,(ofFnC_spec _).2]
  try dsimp only at *
  nlinarith

def childC {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) (c : Color) : Costed.Run (State n) :=
  let a := Costed.filterM (fun p => (decide (p.1=u → p.2=c),2)) s
  let t := saturateC g a.1
  (t.1,a.2+t.2+1)

theorem childC_value {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) (c : Color) :
    (childC g s u c).1=child g s u c := by
  simp only [childC,Costed.filterM_value,saturateC_result,child,assigned]

theorem childC_bound {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) (c : Color)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    (childC g s u c).2 ≤ 6*s.length+polynomial n+2 := by
  have ha := Costed.filterM_bound (fun p : Fin n×Color => (decide (p.1=u → p.2=c),2)) s 2 (by intro p hp; rfl)
  have hl : (Costed.filterM (fun p : Fin n×Color => (decide (p.1=u → p.2=c),2)) s).1.length≤3*n := by
    rw [Costed.filterM_value]; exact Nat.le_trans (List.length_filter_le _ _) hs
  have ht := polynomial_bound g _ hl he
  simp only [childC]
  try dsimp only at *
  nlinarith

def b1ChildrenC {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) : Costed.Run (List (Color×State n)) :=
  let cs := ofFnC (fun c : Color => c)
  let r := Costed.filterMapM (fun c =>
    let m := memC (u,c) s
    if m.1 then
      let t := childC g s u c
      let e := rejectC t.1
      (if e.1 then none else some (c,t.1),m.2+t.2+e.2+3)
    else (none,m.2+1)) cs.1
  (r.1,cs.2+r.2+1)

theorem b1ChildrenC_value {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) :
    (b1ChildrenC g s u).1=b1Children g s u := by
  simp only [b1ChildrenC,Costed.filterMapM_value,(ofFnC_spec _).1,memC_result,childC_value,
    (rejectC_spec _).1,b1Children,List.finRange]
  congr 1
  funext c
  split_ifs <;> simp_all [sem]

def b1Budget (n : Nat) := 3*(21*n+polynomial n+n*(9*n+14)+n+12)+6

theorem b1ChildrenC_bound {n : Nat} (g : EGraph n) (s : State n) (u : Fin n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    (b1ChildrenC g s u).2 ≤ b1Budget n := by
  have h := Costed.filterMapM_bound (fun c =>
    let m := memC (u,c) s
    if m.1 then
      let t := childC g s u c
      let e := rejectC t.1
      (if e.1 then none else some (c,t.1),m.2+t.2+e.2+3)
    else (none,m.2+1)) (ofFnC (fun c : Color => c)).1
    (21*n+polynomial n+n*(9*n+14)+n+9) (by
      intro c hc
      have hm := memC_bound (u,c) s
      have ht := childC_bound g s u c hs he
      have hl : (childC g s u c).1.length≤3*n := by
        rw [childC_value]
        exact Nat.le_trans (saturate_spec g (assigned s u c)).2.2.1 (Nat.le_trans (assigned_length s u c) hs)
      have hr := (rejectC_spec (childC g s u c).1).2
      have hp := Nat.mul_le_mul_left n (show 3*(childC g s u c).1.length+14≤9*n+14 by omega)
      dsimp only
      split <;> omega)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [b1ChildrenC,(ofFnC_spec _).1,(ofFnC_spec _).2,b1Budget]
  try dsimp only at *
  nlinarith

theorem binary_flags {n : Nat} (s : State n) (v : Fin n) : Binary s v ↔
    (sem s v 0 ∧ sem s v 1 ∧ ¬sem s v 2) ∨
    (sem s v 0 ∧ ¬sem s v 1 ∧ sem s v 2) ∨
    (¬sem s v 0 ∧ sem s v 1 ∧ sem s v 2) := by
  constructor
  · rintro ⟨a,b,hab,h⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    fin_cases a <;> fin_cases b <;> norm_num at hab h0 h1 h2 ⊢ <;> tauto
  · rintro (h|h|h)
    · refine ⟨0,1,by decide,?_⟩
      intro k; fin_cases k <;> simp_all
    · refine ⟨0,2,by decide,?_⟩
      intro k; fin_cases k <;> simp_all
    · refine ⟨1,2,by decide,?_⟩
      intro k; fin_cases k <;> simp_all

def binaryC {n : Nat} (s : State n) (v : Fin n) : Costed.Run Bool :=
  let a := memC (v,(0 : Color)) s
  let b := memC (v,(1 : Color)) s
  let c := memC (v,(2 : Color)) s
  ((a.1 && b.1 && !c.1) || (a.1 && !b.1 && c.1) || (!a.1 && b.1 && c.1),a.2+b.2+c.2+10)

theorem binaryC_value {n : Nat} (s : State n) (v : Fin n) : (binaryC s v).1=decide (Binary s v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [binaryC,memC_result,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not,binary_flags,sem]
  tauto

theorem binaryC_bound {n : Nat} (s : State n) (v : Fin n) : (binaryC s v).2≤3*s.length+13 := by
  have h0 := memC_bound (v,(0 : Color)) s
  have h1 := memC_bound (v,(1 : Color)) s
  have h2 := memC_bound (v,(2 : Color)) s
  simp only [binaryC]
  try dsimp only at *
  nlinarith

def binaryPathC {n : Nat} (g : EGraph n) (s : State n) (v u x : Fin n) : Costed.Run Bool :=
  let t := ternaryC s u
  let b := binaryC s x
  let a := memC (v,x) g.edges
  let d := memC (x,u) g.edges
  (decide (u≠v) && t.1 && b.1 && a.1 && d.1,t.2+b.2+a.2+d.2+5)

theorem binaryPathC_value {n : Nat} (g : EGraph n) (s : State n) (v u x : Fin n) :
    (binaryPathC g s v u x).1=decide (BinaryPath g s v u x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [binaryPathC,ternaryC_result,binaryC_value,memC_result,Bool.and_eq_true,
    decide_eq_true_eq,BinaryPath,EGraph.graph]
  tauto

def pathBudget (m e : Nat) := 6*m+2*e+26

theorem binaryPathC_bound {n : Nat} (g : EGraph n) (s : State n) (v u x : Fin n) :
    (binaryPathC g s v u x).2≤pathBudget s.length g.edges.length := by
  have ht := ternaryC_bound s u
  have hb := binaryC_bound s x
  have ha := memC_bound (v,x) g.edges
  have hd := memC_bound (x,u) g.edges
  simp only [binaryPathC,pathBudget]
  try dsimp only at *
  nlinarith

def destC {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n) : Costed.Run Bool :=
  let vs := ofFnC (fun x : Fin n => x)
  let q := findPC (binaryPathC g s v u) vs.1
  (q.1.isSome,vs.2+q.2+1)

def witnessC {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n) : Costed.Run (Fin n) :=
  let vs := ofFnC (fun x : Fin n => x)
  let q := findPC (binaryPathC g s v u) vs.1
  (q.1.getD v,vs.2+q.2+1)

theorem destC_value {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n) :
    (destC g s v u).1=decide (Dest g s v u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [destC,findPC_value,binaryPathC_value,(ofFnC_spec _).1,Dest,List.finRange,
    decide_eq_true_eq,List.find?_isSome,List.any_eq_true]

theorem witnessC_value {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n) :
    (witnessC g s v u).1=witness g s v u := by
  simp only [witnessC,findPC_value,binaryPathC_value,(ofFnC_spec _).1,witness,List.finRange]

def witnessBudget (n m e : Nat) := n*(pathBudget m e+3)+n+3

theorem witnessC_bound {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n) :
    (witnessC g s v u).2≤witnessBudget n s.length g.edges.length := by
  have h := findPC_bound (binaryPathC g s v u) (ofFnC (fun x : Fin n => x)).1
    (pathBudget s.length g.edges.length) (by intro x hx; exact binaryPathC_bound g s v u x)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [witnessC,witnessBudget,(ofFnC_spec _).1,(ofFnC_spec _).2]
  try dsimp only at *
  nlinarith

theorem destC_bound {n : Nat} (g : EGraph n) (s : State n) (v u : Fin n) :
    (destC g s v u).2≤witnessBudget n s.length g.edges.length :=
  witnessC_bound g s v u

def destCountC {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) : Costed.Run Nat :=
  let vs := ofFnC (fun u : Fin n => u)
  let q := countPC (destC g s v) vs.1
  (q.1,vs.2+q.2+1)

theorem destCountC_value {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) :
    (destCountC g s v).1=destCount g s v := by
  simp only [destCountC,countPC_value,destC_value,(ofFnC_spec _).1,destCount,List.finRange]

def destBudget (n m e : Nat) := n*(witnessBudget n m e+5)+n+5

theorem destCountC_bound {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) :
    (destCountC g s v).2≤destBudget n s.length g.edges.length := by
  have h := countPC_bound (destC g s v) (ofFnC (fun u : Fin n => u)).1
    (witnessBudget n s.length g.edges.length) (by intro u hu; exact destC_bound g s v u)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [destCountC,destBudget,(ofFnC_spec _).1,(ofFnC_spec _).2]
  try dsimp only at *
  nlinarith

def hitsC {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) (c : Color) : Costed.Run Nat :=
  let vs := ofFnC (fun u : Fin n => u)
  let q := countPC (fun u =>
    let d := destC g s v u
    let w := witnessC g s v u
    let m := memC (w.1,c) s
    (d.1 && m.1,d.2+w.2+m.2+1)) vs.1
  (q.1,vs.2+q.2+1)

theorem hitsC_value {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    (hitsC g s v c).1=hits g s v c := by
  simp only [hitsC,countPC_value,(ofFnC_spec _).1,destC_value,witnessC_value,memC_result,hits,List.finRange]
  apply List.countP_congr
  intro u hu
  simp [hit,sem]

def hitsBudget (n m e : Nat) := n*(2*witnessBudget n m e+m+7)+n+5

theorem hitsC_bound {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) (c : Color) :
    (hitsC g s v c).2≤hitsBudget n s.length g.edges.length := by
  have h := countPC_bound (fun u =>
    let d := destC g s v u
    let w := witnessC g s v u
    let m := memC (w.1,c) s
    (d.1 && m.1,d.2+w.2+m.2+1)) (ofFnC (fun u : Fin n => u)).1
    (2*witnessBudget n s.length g.edges.length+s.length+2) (by
      intro u hu
      have hd := destC_bound g s v u
      have hw := witnessC_bound g s v u
      have hm := memC_bound ((witnessC g s v u).1,c) s
      dsimp only; omega)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [hitsC,hitsBudget,(ofFnC_spec _).1,(ofFnC_spec _).2]
  try dsimp only at *
  nlinarith

def bestColorC {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) : Costed.Run Color :=
  let a := hitsC g s v 0
  let b := hitsC g s v 1
  let c := hitsC g s v 2
  (if a.1≥b.1 ∧ a.1≥c.1 then 0 else if b.1≥c.1 then 1 else 2,a.2+b.2+c.2+4)

theorem bestColorC_value {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) :
    (bestColorC g s v).1=bestColor g s v := by simp only [bestColorC,hitsC_value,bestColor]

theorem bestColorC_bound {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) :
    (bestColorC g s v).2≤3*hitsBudget n s.length g.edges.length+4 := by
  have ha := hitsC_bound g s v 0
  have hb := hitsC_bound g s v 1
  have hc := hitsC_bound g s v 2
  simp only [bestColorC]
  try dsimp only at *
  nlinarith

def findB2C {n : Nat} (g : EGraph n) (s : State n) (E : Nat) : Costed.Run (Option (Fin n)) :=
  let vs := ofFnC (fun v : Fin n => v)
  let q := findPC (fun v =>
    let t := ternaryC s v
    let d := destCountC g s v
    (t.1 && decide (E≤d.1),t.2+d.2+1)) vs.1
  (q.1,vs.2+q.2+1)

theorem findB2C_value {n : Nat} (g : EGraph n) (s : State n) (E : Nat) :
    (findB2C g s E).1=findB2 g s E := by
  simp only [findB2C,findPC_value,(ofFnC_spec _).1,ternaryC_result,destCountC_value,findB2,List.finRange]
  congr 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp

def findB2Budget (n m e : Nat) := n*(3*m+destBudget n m e+10)+n+3

theorem findB2C_bound {n : Nat} (g : EGraph n) (s : State n) (E : Nat) :
    (findB2C g s E).2≤findB2Budget n s.length g.edges.length := by
  have h := findPC_bound (fun v =>
    let t := ternaryC s v
    let d := destCountC g s v
    (t.1 && decide (E≤d.1),t.2+d.2+1)) (ofFnC (fun v : Fin n => v)).1
    (3*s.length+destBudget n s.length g.edges.length+7) (by
      intro v hv
      have ht := ternaryC_bound s v
      have hd := destCountC_bound g s v
      dsimp only; omega)
  simp only [(ofFnC_spec _).1,List.length_ofFn] at h
  simp only [findB2C,findB2Budget,(ofFnC_spec _).1,(ofFnC_spec _).2]
  try dsimp only at *
  nlinarith

def shortChildC {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) (c : Color) : Costed.Run (State n) :=
  let a := Costed.filterM (fun p => (decide (p.1=u → p.2≠c),2)) s
  let t := saturateC g a.1
  (t.1,a.2+t.2+1)

theorem shortChildC_value {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) (c : Color) :
    (shortChildC g s u c).1=shortChild g s u c := by
  simp only [shortChildC,Costed.filterM_value,saturateC_result,shortChild,excluded]

theorem shortChildC_bound {n : Nat} (g : EGraph n) (s : State n) (u : Fin n) (c : Color)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    (shortChildC g s u c).2 ≤ 6*s.length+polynomial n+2 := by
  have ha := Costed.filterM_bound (fun p : Fin n×Color => (decide (p.1=u → p.2≠c),2)) s 2 (by intro p hp; rfl)
  have hl : (Costed.filterM (fun p : Fin n×Color => (decide (p.1=u → p.2≠c),2)) s).1.length≤3*n := by
    rw [Costed.filterM_value]; exact Nat.le_trans (List.length_filter_le _ _) hs
  have ht := polynomial_bound g _ hl he
  simp only [shortChildC]
  try dsimp only at *
  nlinarith

def b2ChildrenC {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) : Costed.Run (List (State n)) :=
  let c := bestColorC g s v
  let short := shortChildC g s v c.1
  let long := childC g s v c.1
  let kept := Costed.filterM (fun t => let r := rejectC t; (!r.1,r.2+1)) [short.1,long.1]
  (kept.1,c.2+short.2+long.2+kept.2+4)

theorem b2ChildrenC_value {n : Nat} (g : EGraph n) (s : State n) (v : Fin n) :
    (b2ChildrenC g s v).1=b2Children g s v := by
  simp only [b2ChildrenC,Costed.filterM_value,bestColorC_value,shortChildC_value,childC_value,
    (rejectC_spec _).1,b2Children]

def b2Budget (n : Nat) := 3*hitsBudget n (3*n) (n*n)+2*(18*n+polynomial n+2)+
  2*(n*(9*n+14)+n+8)+10

theorem b2ChildrenC_bound {n : Nat} (g : EGraph n) (s : State n) (v : Fin n)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    (b2ChildrenC g s v).2≤b2Budget n := by
  have hc := bestColorC_bound g s v
  have hh : hitsBudget n s.length g.edges.length≤hitsBudget n (3*n) (n*n) := by
    unfold hitsBudget witnessBudget pathBudget
    gcongr
  let c := (bestColorC g s v).1
  have hshort := shortChildC_bound g s v c hs he
  have hlong := childC_bound g s v c hs he
  have hslen : (shortChildC g s v c).1.length≤3*n := by
    rw [shortChildC_value]
    exact Nat.le_trans (saturate_spec g (excluded s v c)).2.2.1 (Nat.le_trans (excluded_length s v c) hs)
  have hllen : (childC g s v c).1.length≤3*n := by
    rw [childC_value]
    exact Nat.le_trans (saturate_spec g (assigned s v c)).2.2.1 (Nat.le_trans (assigned_length s v c) hs)
  have hk := Costed.filterM_bound (fun t : State n => let r := rejectC t; (!r.1,r.2+1))
    [(shortChildC g s v c).1,(childC g s v c).1] (n*(9*n+14)+n+4) (by
      intro t ht
      have htlen : t.length≤3*n := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl|rfl
        · exact hslen
        · exact hllen
      have hr := (rejectC_spec t).2
      have hp := Nat.mul_le_mul_left n (show 3*t.length+14≤9*n+14 by omega)
      dsimp only; omega)
  simp only [List.length_cons,List.length_nil] at hk
  change (bestColorC g s v).2+(shortChildC g s v c).2+(childC g s v c).2+
    (Costed.filterM (fun t : State n => let r := rejectC t; (!r.1,r.2+1))
      [(shortChildC g s v c).1,(childC g s v c).1]).2+4≤b2Budget n
  unfold b2Budget
  try dsimp only at *
  nlinarith

theorem findB1C_polynomial {n : Nat} (g : EGraph n) (s : State n) (D : Nat)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    (findB1C g s D).2≤n*(degreeBudget n (3*n) (n*n)+4)+n+3 := by
  apply (findB1C_bound g s D).trans
  unfold degreeBudget
  gcongr

theorem findB2C_polynomial {n : Nat} (g : EGraph n) (s : State n) (E : Nat)
    (hs : s.length≤3*n) (he : g.edges.length≤n*n) :
    (findB2C g s E).2≤findB2Budget n (3*n) (n*n) := by
  apply (findB2C_bound g s E).trans
  unfold findB2Budget destBudget witnessBudget pathBudget
  gcongr

end Exec
end SmallDiameterColoring
