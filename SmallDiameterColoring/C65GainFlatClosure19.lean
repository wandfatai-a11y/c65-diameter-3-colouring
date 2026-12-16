import SmallDiameterColoring.C65GainFlat19

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec SIM14 SIM14.Propagation

def domQueryC19 {n : Nat} (s : Flat19 n) (u : Fin n) (c : Color) : Bool × Nat :=
  memC (u,c) s.domains

def tableQueryC19 {n : Nat} (s : Flat19 n) (u v : Fin n) (a b : Color) : Bool × Nat :=
  memC (atomKey19 u a,atomKey19 v b) s.tables

def eligibleC19 {n : Nat} (s : Flat19 n) (m : ClosureMove n) : Bool × Nat :=
  let a := domQueryC19 s m.1 0
  let b := domQueryC19 s m.1 1
  let c := domQueryC19 s m.1 2
  let z := domQueryC19 s m.2.2.1 m.2.2.2
  let t := tableQueryC19 s m.1 m.2.2.1 m.2.1 m.2.2.2
  ((a.1 == decide ((0:Color)=m.2.1)) && (b.1 == decide ((1:Color)=m.2.1)) &&
    (c.1 == decide ((2:Color)=m.2.1)) && z.1 && t.1,
    40+a.2+b.2+c.2+z.2+t.2)

theorem eligible_result19 {n : Nat} (s : Flat19 n) (m : ClosureMove n) :
    (eligibleC19 s m).1=decide (ClosureEligible (decode19 s) m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [eligibleC19,domQueryC19,tableQueryC19,memC_result,Bool.and_eq_true,
    beq_iff_eq,decide_eq_decide,decide_eq_true_eq,ClosureEligible]
  have singleton : (decode19 s).dom m.1={m.2.1} ↔
      (sem s.domains m.1 0 ↔ (0:Color)=m.2.1) ∧
      (sem s.domains m.1 1 ↔ (1:Color)=m.2.1) ∧
      (sem s.domains m.1 2 ↔ (2:Color)=m.2.1) := by
    constructor
    · intro h
      have all : ∀c,sem s.domains m.1 c ↔ c=m.2.1 := by
        intro c; rw [←decode_dom19,h,Finset.mem_singleton]
      exact ⟨all 0,all 1,all 2⟩
    · intro h
      have all := (forall_colors (fun c => sem s.domains m.1 c ↔ c=m.2.1)).mpr h
      ext c
      simpa only [Finset.mem_singleton] using (decode_dom19 s _ c).trans (all c)
  rw [singleton,decode_dom19,decode_table19]
  simp only [and_assoc,sem]

theorem eligible_cost19 {n : Nat} (s : Flat19 n) (m : ClosureMove n) :
    (eligibleC19 s m).2≤4*s.domains.length+s.tables.length+45 := by
  have a := memC_bound (m.1,(0:Color)) s.domains
  have b := memC_bound (m.1,(1:Color)) s.domains
  have c := memC_bound (m.1,(2:Color)) s.domains
  have z := memC_bound (m.2.2.1,m.2.2.2) s.domains
  have t := memC_bound (atomKey19 m.1 m.2.1,atomKey19 m.2.2.1 m.2.2.2) s.tables
  dsimp [eligibleC19,domQueryC19,tableQueryC19]
  omega

def findC19 {n : Nat} (s : Flat19 n) : List (ClosureMove n) → Option (ClosureMove n) × Nat
  | [] => (none,1)
  | m::ms =>
    let q := eligibleC19 s m
    if q.1 then (some m,q.2+1) else
      let tail := findC19 s ms
      (tail.1,q.2+1+tail.2)

theorem find_result19 {n : Nat} (s : Flat19 n) (ms : List (ClosureMove n)) :
    (findC19 s ms).1=ms.find? (fun m => decide (ClosureEligible (decode19 s) m)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [findC19,eligible_result19,List.find?_cons]; split <;> simp_all

theorem find_cost19 {n : Nat} (s : Flat19 n) (ms : List (ClosureMove n)) :
    (findC19 s ms).2≤ms.length*(4*s.domains.length+s.tables.length+46)+1 := by
  induction ms with
  | nil => simp [findC19]
  | cons m ms ih =>
    have first := eligible_cost19 s m
    simp only [findC19]
    split <;> simp only [List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

def eraseC19 {n : Nat} (s : Flat19 n) (u : Fin n) (c : Color) : Flat19 n × Nat :=
  let r := Exec.eraseC u c s.domains
  ({s with domains := r.1},4+r.2+s.domains.length)

theorem erase_result19 {n : Nat} (s : Flat19 n) (u : Fin n) (c : Color) :
    (eraseC19 s u c).1=eraseFlat19 s u c ∧ (eraseC19 s u c).2=2*s.domains.length+5 := by
  simp only [eraseC19,eraseFlat19,(eraseC_spec s.domains u c).1,(eraseC_spec s.domains u c).2]
  exact ⟨True.intro,by omega⟩

def closeRawC19 {n : Nat} (s : Flat19 n) : Flat19 n × Nat :=
  let found := findC19 s (closureMoves n)
  match h : found.1 with
  | none => (s,100*(9*n*n+3*n+1)+found.2)
  | some m =>
    let erased := eraseC19 s m.2.2.1 m.2.2.2
    let tail := closeRawC19 erased.1
    (tail.1,100*(9*n*n+3*n+1)+found.2+erased.2+4+tail.2)
termination_by s.domains.length
decreasing_by
  have hs : (findC19 s (closureMoves n)).1=some m := h
  have eligible : ClosureEligible (decode19 s) m := findClosureMove_some _ m
    (by simpa only [find_result19,findClosureMove] using hs)
  rw [(erase_result19 s _ _).1]
  exact erase_decreases _ _ _ ((decode_dom19 s _ _).mp eligible.2.1)

theorem closeRaw_result19 {n : Nat} (s : Flat19 n) :
    decode19 (closeRawC19 s).1=(closeRawC (decode19 s)).1 := by
  rw [closeRawC19,closeRawC]
  dsimp only
  have q : (findC19 s (closureMoves n)).1=findClosureMove (decode19 s) := find_result19 s _
  split <;> split
  · rfl
  · rename_i h1 m h2
    rw [q,h2] at h1
    contradiction
  · rename_i m h1 h2
    rw [q,h2] at h1
    contradiction
  · rename_i m h1 m' h2
    have eq : m=m' := Option.some.inj ((h1.symm.trans q).trans h2)
    subst m'
    rw [closeRaw_result19,(erase_result19 s _ _).1,eraseFlat_decode19]
    rfl
termination_by s.domains.length
decreasing_by
  all_goals
    rw [(erase_result19 _ _ _).1]
    apply erase_decreases
    apply (decode_dom19 _ _ _).mp
    apply (findClosureMove_some _ _ ?_).2.1
    unfold findClosureMove
    rw [←find_result19]
    assumption

def rawRound19 (n L T : Nat) : Nat :=
  100*(9*n*n+3*n+1)+(9*n*n)*(4*L+T+46)+2*L+10

theorem closeRaw_cost19 {n : Nat} (s : Flat19 n) :
    (closeRawC19 s).2≤(s.domains.length+1)*rawRound19 n s.domains.length s.tables.length := by
  rw [closeRawC19]
  dsimp only
  have scan := find_cost19 s (closureMoves n)
  rw [closureMoves_length] at scan
  split
  · have positive : 1≤s.domains.length+1 := by omega
    exact (by
      have scaled := Nat.mul_le_mul_right (rawRound19 n s.domains.length s.tables.length) positive
      unfold rawRound19 at scaled ⊢
      omega)
  · rename_i m h
    have eligible : ClosureEligible (decode19 s) m := findClosureMove_some _ m
      (by simpa only [find_result19,findClosureMove] using h)
    have dec := erase_decreases s.domains m.2.2.1 m.2.2.2 ((decode_dom19 s _ _).mp eligible.2.1)
    have ih := closeRaw_cost19 (eraseC19 s m.2.2.1 m.2.2.2).1
    have erased := erase_result19 s m.2.2.1 m.2.2.2
    rw [erased.1] at ih ⊢
    rw [erased.2]
    change (closeRawC19 (eraseFlat19 s m.2.2.1 m.2.2.2)).2≤
      ((eraseFlat19 s m.2.2.1 m.2.2.2).domains.length+1)*
        rawRound19 n (eraseFlat19 s m.2.2.1 m.2.2.2).domains.length s.tables.length at ih
    have smaller : (eraseFlat19 s m.2.2.1 m.2.2.2).domains.length<s.domains.length := dec
    have mono : rawRound19 n (eraseFlat19 s m.2.2.1 m.2.2.2).domains.length s.tables.length≤
        rawRound19 n s.domains.length s.tables.length := by
      unfold rawRound19
      have scaled := Nat.mul_le_mul_left (9*n*n)
        (show 4*(eraseFlat19 s m.2.2.1 m.2.2.2).domains.length+s.tables.length+46≤4*s.domains.length+s.tables.length+46 by omega)
      omega
    have paid := ih.trans (Nat.mul_le_mul_left _ mono)
    have slots : (eraseFlat19 s m.2.2.1 m.2.2.2).domains.length+1≤s.domains.length := smaller
    have cost := paid.trans (Nat.mul_le_mul_right (rawRound19 n s.domains.length s.tables.length) slots)
    unfold rawRound19 at cost ⊢
    simp only [Nat.add_mul,Nat.one_mul]
    omega
termination_by s.domains.length
decreasing_by
  all_goals
    rw [(erase_result19 _ _ _).1]
    apply erase_decreases
    apply (decode_dom19 _ _ _).mp
    apply (findClosureMove_some _ _ ?_).2.1
    unfold findClosureMove
    rw [←find_result19]
    assumption

end SmallDiameterColoring.D3C65.Gain.Physical19
