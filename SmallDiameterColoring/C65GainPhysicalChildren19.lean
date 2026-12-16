import SmallDiameterColoring.C65GainFlatNormalize19
import SmallDiameterColoring.C65GainQueryRAM19
import SmallDiameterColoring.C65GainPersistence18

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec

def pinDomainsC19 {n : Nat} (u : Fin n) (a : Color) : State n → State n × Nat
  | [] => ([],1)
  | p::ps =>
    let tail := pinDomainsC19 u a ps
    (if p.1≠u ∨ p.2=a then p::tail.1 else tail.1,tail.2+6)

theorem pinDomains_result19 {n : Nat} (xs : State n) (u : Fin n) (a : Color) :
    (pinDomainsC19 u a xs).1=xs.filter (fun p => decide (p.1≠u ∨ p.2=a)) ∧
      (pinDomainsC19 u a xs).2=6*xs.length+1 := by
  induction xs with
  | nil => simp [pinDomainsC19]
  | cons p ps ih => simp [pinDomainsC19,ih.1,ih.2,List.filter_cons]; omega

def pinC19 {n : Nat} (s : Flat19 n) (u : Fin n) (a : Color) : Flat19 n × Nat :=
  let r := pinDomainsC19 u a s.domains
  ({s with domains := r.1},r.2+4)

theorem pin_result19 {n : Nat} (s : Flat19 n) (u : Fin n) (a : Color) :
    decode19 (pinC19 s u a).1=Gain.pin (decode19 s) u a := by
  apply Storage18.instance_fields_ext18
  · funext v
    ext c
    simp only [pinC19,decode19,(pinDomains_result19 s.domains u a).1,Gain.pin,restrict,
      Finset.mem_filter,Finset.mem_univ,true_and,sem,List.mem_filter,decide_eq_true_eq]
  · rfl

theorem pin_shape_cost19 {n : Nat} (s : Flat19 n) (u : Fin n) (a : Color) :
    (pinC19 s u a).1.domains.length≤s.domains.length ∧
    (pinC19 s u a).1.tables=s.tables ∧ (pinC19 s u a).2=6*s.domains.length+5 := by
  refine ⟨?_,rfl,?_⟩
  · change (pinDomainsC19 u a s.domains).1.length≤_
    rw [(pinDomains_result19 s.domains u a).1]
    exact List.length_filter_le _ _
  · change (pinDomainsC19 u a s.domains).2+4=_
    rw [(pinDomains_result19 s.domains u a).2]

def childC19 {n : Nat} (s : Flat19 n) (u : Fin n) (a : Color) : Flat19 n × Nat :=
  let pinned := pinC19 s u a
  let closed := closeC19 pinned.1
  (closed.1,pinned.2+closed.2+4)

def shortChildC19 {n : Nat} (s : Flat19 n) (u : Fin n) (a : Color) : Flat19 n × Nat :=
  let erased := eraseC19 s u a
  let closed := closeC19 erased.1
  (closed.1,erased.2+closed.2+4)

def twoChildC19 {n : Nat} (s : Flat19 n) (u v : Fin n) (a b : Color) : Flat19 n × Nat :=
  let first := pinC19 s u a
  let second := pinC19 first.1 v b
  let closed := closeC19 second.1
  (closed.1,first.2+second.2+closed.2+8)

theorem child_source19 {n : Nat} (s : Flat19 n) (u : Fin n) (a : Color) :
    decode19 (childC19 s u a).1=Gain.child (decode19 s) u a := by
  dsimp only [childC19]
  rw [close_result19,pin_result19]
  rfl

theorem shortChild_source19 {n : Nat} (s : Flat19 n) (u : Fin n) (a : Color) :
    decode19 (shortChildC19 s u a).1=Gain.shortChild (decode19 s) u a := by
  dsimp only [shortChildC19]
  rw [close_result19,(erase_result19 s u a).1,eraseFlat_decode19]
  rfl

theorem twoChild_source19 {n : Nat} (s : Flat19 n) (u v : Fin n) (a b : Color) :
    decode19 (twoChildC19 s u v a b).1=Gain.twoChild (decode19 s) u v a b := by
  dsimp only [twoChildC19]
  rw [close_result19,pin_result19,pin_result19]
  rfl

theorem child_cost19 {n : Nat} (s : Flat19 n) (u : Fin n) (a : Color)
    (hl : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n) :
    (childC19 s u a).2≤100100*(n+3)^5 := by
  have shape := pin_shape_cost19 s u a
  have cost := close_polynomial19 (pinC19 s u a).1 (shape.1.trans hl) (by simpa only [shape.2.1] using ht)
  change (pinC19 s u a).2+(closeC19 (pinC19 s u a).1).2+4≤_
  rw [shape.2.2]
  have extra : 6*(3*n)+9≤100*(n+3)^5 := by ring_nf; omega
  omega

theorem twoChild_cost19 {n : Nat} (s : Flat19 n) (u v : Fin n) (a b : Color)
    (hl : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n) :
    (twoChildC19 s u v a b).2≤100200*(n+3)^5 := by
  have one := pin_shape_cost19 s u a
  have two := pin_shape_cost19 (pinC19 s u a).1 v b
  have cost := close_polynomial19 (pinC19 (pinC19 s u a).1 v b).1
    (two.1.trans (one.1.trans hl)) (by simpa only [two.2.1,one.2.1] using ht)
  change (pinC19 s u a).2+(pinC19 (pinC19 s u a).1 v b).2+
    (closeC19 (pinC19 (pinC19 s u a).1 v b).1).2+8≤_
  rw [one.2.2,two.2.2]
  have extra : 12*(3*n)+18≤200*(n+3)^5 := by ring_nf; omega
  omega

-- The guess is a physical list. Its lookup is traversed and paid, rather
-- than accepting an arbitrary colouring callback as a unit operation.
def colorGetC19 : List Color → Nat → Color × Nat
  | [],_ => (0,1)
  | c::_,0 => (c,1)
  | _::cs,k+1 => let r:=colorGetC19 cs k; (r.1,r.2+2)

theorem colorGet_spec19 (xs : List Color) (k : Nat) :
    (colorGetC19 xs k).1=xs.getD k 0 ∧ (colorGetC19 xs k).2≤2*xs.length+1 := by
  induction xs generalizing k with
  | nil => simp [colorGetC19]
  | cons c cs ih =>
    cases k with
    | zero => simp [colorGetC19]
    | succ k =>
      have h := ih k
      simp only [colorGetC19,List.getD_cons_succ,List.length_cons]
      exact ⟨h.1,by omega⟩

end SmallDiameterColoring.D3C65.Gain.Physical19
