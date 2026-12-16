import SmallDiameterColoring.CommonMachine14
import Mathlib.Data.Nat.Size

namespace SmallDiameterColoring.CommonMemory14

-- A finite heap of first-order cells. Zero is the null address for nil.
-- No cell carries a host function, source result, or cost observer.
inductive Cell where
  | atom (value : Nat)
  | pair (left right : Nat)
  deriving DecidableEq, Repr

abbrev Heap := List Cell

def indexTariff (n : Nat) : Nat := 16*(n.size+2)^3

theorem indexTariff_mono {n m : Nat} (h : n≤m) : indexTariff n ≤ indexTariff m := by
  unfold indexTariff
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have hs := Nat.size_le_size h; omega) _)

def Cell.bits : Cell → Nat
  | .atom n => n.size+3
  | .pair p q => p.size+q.size+3

def bits (h : Heap) : Nat := (h.map Cell.bits).sum+1

theorem cell_bits_positive (cell : Cell) : 1≤cell.bits := by
  cases cell <;> simp [Cell.bits]

theorem length_le_bits (h : Heap) : h.length+1≤bits h := by
  induction h with
  | nil => simp [bits]
  | cons c tail ih =>
    have hc := cell_bits_positive c
    simp only [bits,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

-- Each visited cell is charged for its fields and the current binary index.
-- Equality/decrement of the index are explicit scalar actions, not callbacks.
def readAt : Heap → Nat → Option Cell × Nat
  | [],k => (none,indexTariff k+1)
  | cell::_,0 => (some cell,cell.bits+2)
  | cell::tail,k+1 => let r := readAt tail k; (r.1,r.2+cell.bits+indexTariff (k+1)+2)

def read (h : Heap) : Nat → Option Cell × Nat
  | 0 => (none,1)
  | p+1 => readAt h p

inductive ReadAt : Heap → Nat → Option Cell → Nat → Prop where
  | empty (k) : ReadAt [] k none (indexTariff k+1)
  | here (c tail) : ReadAt (c::tail) 0 (some c) (c.bits+2)
  | next {tail k result ticks} (c : Cell) (rest : ReadAt tail k result ticks) :
      ReadAt (c::tail) (k+1) result (ticks+c.bits+indexTariff (k+1)+2)

theorem readAt_trace (h : Heap) (k : Nat) : ReadAt h k (readAt h k).1 (readAt h k).2 := by
  induction h generalizing k with
  | nil => exact .empty k
  | cons c tail ih => cases k with
    | zero => exact .here c tail
    | succ k => exact .next c (ih k)

theorem readAt_sound {h k r t} (run : ReadAt h k r t) : readAt h k=(r,t) := by
  induction run with
  | empty => rfl
  | here => rfl
  | next c rest ih => simp only [readAt,ih]

theorem readAt_success_lt (h : Heap) (k : Nat) (cell : Cell)
    (hr : (readAt h k).1=some cell) : k<h.length := by
  induction h generalizing k with
  | nil => simp [readAt] at hr
  | cons c tail ih => cases k with
    | zero => simp
    | succ k =>
      have hp := ih k (by simpa [readAt] using hr)
      simpa only [List.length_cons] using Nat.succ_lt_succ hp

theorem read_success_bounds (h : Heap) (p : Nat) (cell : Cell)
    (hr : (read h p).1=some cell) : 0<p ∧ p≤h.length := by
  cases p with
  | zero => simp [read] at hr
  | succ p => have hp := readAt_success_lt h p cell hr; omega

theorem readAt_append_old (h extra : Heap) (k : Nat) (hk : k<h.length) :
    readAt (h++extra) k=readAt h k := by
  induction h generalizing k with
  | nil => simp at hk
  | cons c tail ih => cases k with
    | zero => rfl
    | succ k =>
      have he := ih k (by simpa using hk)
      simp only [List.cons_append,readAt,he]

theorem read_append_old (h extra : Heap) (p : Nat) (hp : p≤h.length) :
    read (h++extra) p=read h p := by
  cases p with
  | zero => rfl
  | succ p => exact readAt_append_old h extra p (by omega)

theorem readAt_append_new (h : Heap) (c : Cell) :
    (readAt (h++[c]) h.length).1=some c := by
  induction h with
  | nil => rfl
  | cons d tail ih => simpa [readAt] using ih

structure Allocation where
  memory : Heap
  address : Nat
  cost : Nat
  deriving Repr

-- A recursive append allocator. Both traversal/copy of old cells and every
-- increment of the returned address are charged by their binary fields.
def allocate : Heap → Cell → Allocation
  | [],c => ⟨[c],1,c.bits+indexTariff 1+3⟩
  | head::tail,c =>
      let a := allocate tail c
      ⟨head::a.memory,a.address+1,a.cost+head.bits+indexTariff (a.address+1)+3⟩

inductive Allocates (c : Cell) : Heap → Allocation → Prop where
  | empty : Allocates c [] ⟨[c],1,c.bits+indexTariff 1+3⟩
  | next {tail a} (head : Cell) (rest : Allocates c tail a) :
      Allocates c (head::tail)
        ⟨head::a.memory,a.address+1,a.cost+head.bits+indexTariff (a.address+1)+3⟩

theorem allocate_trace (h : Heap) (c : Cell) : Allocates c h (allocate h c) := by
  induction h with
  | nil => exact .empty
  | cons head tail ih => exact .next head ih

theorem allocate_sound {c h a} (run : Allocates c h a) : allocate h c=a := by
  induction run with
  | empty => rfl
  | next head rest ih => simp only [allocate,ih]

theorem allocate_memory (h : Heap) (c : Cell) : (allocate h c).memory=h++[c] := by
  induction h with
  | nil => rfl
  | cons head tail ih => simp [allocate,ih]

theorem allocate_address (h : Heap) (c : Cell) : (allocate h c).address=h.length+1 := by
  induction h with
  | nil => rfl
  | cons head tail ih => simp only [allocate,ih,List.length_cons]

theorem allocate_new (h : Heap) (c : Cell) :
    (read (allocate h c).memory (allocate h c).address).1=some c := by
  rw [allocate_memory,allocate_address]
  exact readAt_append_new h c

theorem allocate_old (h : Heap) (c : Cell) (p : Nat) (hp : p≤h.length) :
    read (allocate h c).memory p=read h p := by
  rw [allocate_memory]
  exact read_append_old h [c] p hp

-- This is not a bound on the size of an unfolded tree. Old child addresses
-- are shared; each source constructor will allocate exactly one new cell.
def Extends (h h' : Heap) : Prop := ∃ extra, h'=h++extra

theorem extends_refl (h : Heap) : Extends h h := ⟨[],by simp⟩

theorem extends_trans {a b c : Heap} (hab : Extends a b) (hbc : Extends b c) : Extends a c := by
  obtain ⟨x,rfl⟩ := hab
  obtain ⟨y,rfl⟩ := hbc
  exact ⟨x++y,by simp [List.append_assoc]⟩

theorem extends_read {h h' : Heap} (he : Extends h h') (p : Nat) (hp : p≤h.length) :
    read h' p=read h p := by
  obtain ⟨extra,rfl⟩ := he
  exact read_append_old h extra p hp

open SIM14

-- The semantic tree is represented by a DAG: both children may name the same
-- old cell. This relation never requires copying an unfolded Value tree.
inductive Represents (h : Heap) : Nat → Value → Prop where
  | nil : Represents h 0 .nil
  | atom {p n} (head : (read h p).1=some (.atom n)) : Represents h p (.nat n)
  | pair {p a b v w} (head : (read h p).1=some (.pair a b))
      (left : Represents h a v) (right : Represents h b w) : Represents h p (.pair v w)

def RepEnv (h : Heap) (env : List Value) (roots : List Nat) : Prop :=
  List.Forall₂ (fun v p => Represents h p v) env roots

theorem Represents.address_bound {h p v} (hr : Represents h p v) : p≤h.length := by
  cases hr with
  | nil => omega
  | atom hh => exact (read_success_bounds _ _ _ hh).2
  | pair hh => exact (read_success_bounds _ _ _ hh).2

theorem Represents.extend {h h' p v} (hr : Represents h p v) (he : Extends h h') :
    Represents h' p v := by
  induction hr with
  | nil => exact .nil
  | atom hh => exact .atom (by rw [extends_read he _ (read_success_bounds _ _ _ hh).2]; exact hh)
  | pair hh hl hr ihl ihr =>
    exact .pair (by rw [extends_read he _ (read_success_bounds _ _ _ hh).2]; exact hh) ihl ihr

theorem repEnv_extend {h h' env roots} (hr : RepEnv h env roots) (he : Extends h h') :
    RepEnv h' env roots := by
  induction hr with
  | nil => exact .nil
  | cons hhead htail ih => exact .cons (hhead.extend he) ih

theorem repEnv_lookup {h env roots} (hr : RepEnv h env roots) (i : Nat) (v : Value)
    (hv : env[i]?=some v) : ∃ p, roots[i]?=some p ∧ Represents h p v := by
  induction hr generalizing i with
  | nil => simp at hv
  | @cons vhead p env roots hh ht ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at hv; subst v; exact ⟨p,rfl,hh⟩
    | succ i => exact ih i (by simpa using hv)

theorem allocate_extends (h : Heap) (c : Cell) : Extends h (allocate h c).memory :=
  ⟨[c],allocate_memory h c⟩

theorem allocate_represents_atom (h : Heap) (n : Nat) :
    Represents (allocate h (.atom n)).memory (allocate h (.atom n)).address (.nat n) :=
  .atom (allocate_new h (.atom n))

theorem allocate_represents_pair {h p q v w} (hp : Represents h p v) (hq : Represents h q w) :
    Represents (allocate h (.pair p q)).memory (allocate h (.pair p q)).address (.pair v w) :=
  .pair (allocate_new h (.pair p q)) (hp.extend (allocate_extends _ _))
    (hq.extend (allocate_extends _ _))

-- Resource growth pays new atoms by bit width, and pair fields by the final
-- heap's address range. It composes additively over the SAME Eval trace.
def FreshFields (budget extent : Nat) : Cell → Prop
  | .atom n => n.size≤budget
  | .pair p q => p≤extent ∧ q≤extent

def Growth (h h' : Heap) (budget : Nat) : Prop :=
  ∃ extra, h'=h++extra ∧ extra.length≤budget ∧
    ∀ c∈extra, FreshFields budget h'.length c

theorem growth_refl (h : Heap) : Growth h h 0 := ⟨[],by simp,by simp,by simp⟩

theorem Growth.extends {h h' t} (hg : Growth h h' t) : Extends h h' := by
  obtain ⟨extra,he,_,_⟩ := hg
  exact ⟨extra,he⟩

theorem Growth.length_bound {h h' t} (hg : Growth h h' t) : h'.length≤h.length+t := by
  obtain ⟨extra,rfl,hl,_⟩ := hg
  simp only [List.length_append]
  omega

theorem Growth.length_mono {h h' t} (hg : Growth h h' t) : h.length≤h'.length := by
  obtain ⟨extra,rfl,_,_⟩ := hg
  simp

theorem Growth.mono {h h' t u} (hg : Growth h h' t) (htu : t≤u) : Growth h h' u := by
  obtain ⟨extra,he,hl,hf⟩ := hg
  refine ⟨extra,he,hl.trans htu,?_⟩
  intro c hc
  have hh := hf c hc
  cases c <;> simp only [FreshFields] at hh ⊢
  · exact hh.trans htu
  · exact hh

theorem Growth.trans {h h' h'' t u} (ha : Growth h h' t) (hb : Growth h' h'' u) :
    Growth h h'' (t+u) := by
  have hlen := hb.length_mono
  obtain ⟨a,rfl,ha,hfa⟩ := ha
  obtain ⟨b,rfl,hb,hfb⟩ := hb
  refine ⟨a++b,by simp [List.append_assoc],by simp only [List.length_append]; omega,?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have hh := hfa c hc
    cases c <;> simp only [FreshFields] at hh ⊢
    · omega
    · exact ⟨hh.1.trans hlen,hh.2.trans hlen⟩
  · have hh := hfb c hc
    cases c <;> simp only [FreshFields] at hh ⊢
    · omega
    · exact hh

theorem allocate_growth_atom (h : Heap) (n budget : Nat) (hn : n.size≤budget)
    (hpos : 1≤budget) : Growth h (allocate h (.atom n)).memory budget := by
  refine ⟨[.atom n],allocate_memory _ _,by simpa using hpos,?_⟩
  intro c hc
  have he : c=.atom n := by simpa using hc
  subst c
  exact hn

theorem allocate_growth_pair (h : Heap) (p q : Nat) (hp : p≤h.length) (hq : q≤h.length) :
    Growth h (allocate h (.pair p q)).memory 1 := by
  refine ⟨[.pair p q],allocate_memory _ _,by simp,?_⟩
  intro c hc
  have he : c=.pair p q := by simpa using hc
  subst c
  simp only [FreshFields,allocate_memory,List.length_append,List.length_singleton]
  omega

theorem pointer_size_le_self (p : Nat) : p.size≤p :=
  Nat.size_le.mpr (Nat.lt_two_pow_self (n := p))

theorem bits_cons (c : Cell) (h : Heap) : bits (c::h)=c.bits+bits h := by
  simp [bits,Nat.add_assoc]

theorem cell_bits_le {h : Heap} {c : Cell} (hc : c∈h) : c.bits≤bits h := by
  induction h with
  | nil => simp at hc
  | cons d tail ih =>
    rw [bits_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · exact (ih hc).trans (by omega)

theorem bits_le_of_width (h : Heap) (W : Nat) (hw : ∀ c∈h, c.bits≤W) :
    bits h≤h.length*W+1 := by
  induction h with
  | nil => simp [bits]
  | cons c tail ih =>
    have hc := hw c (by simp)
    have ht := ih (by intro d hd; exact hw d (by simp [hd]))
    rw [bits_cons]
    simp only [List.length_cons]
    nlinarith

theorem readAt_cost_bound (h : Heap) (k : Nat) :
    (readAt h k).2≤bits h+(h.length+1)*(indexTariff k+3) := by
  induction h generalizing k with
  | nil => simp [readAt,bits]; omega
  | cons c tail ih =>
    rw [bits_cons]
    cases k with
    | zero => simp [readAt]; nlinarith [show 0≤bits tail from Nat.zero_le _]
    | succ k =>
      have ht := ih k
      have hs := indexTariff_mono (show k≤k+1 by omega)
      have hm := Nat.mul_le_mul_left (tail.length+1) (show indexTariff k+3≤ indexTariff (k+1)+3 by omega)
      simp only [readAt,List.length_cons]
      nlinarith

theorem allocate_cost_bound (h : Heap) (c : Cell) :
    (allocate h c).cost≤bits h+c.bits+(h.length+1)*(indexTariff (h.length+1)+4) := by
  induction h with
  | nil => simp [allocate,bits]; omega
  | cons d tail ih =>
    have hs := indexTariff_mono (show tail.length+1≤tail.length+2 by omega)
    have hm := Nat.mul_le_mul_left (tail.length+1)
      (show indexTariff (tail.length+1)+4≤ indexTariff (tail.length+2)+4 by omega)
    simp only [allocate,allocate_address,List.length_cons,bits_cons]
    nlinarith

def WidthFits (B : Nat) (h : Heap) : Prop := ∀ c∈h, match c with
  | .atom n => n.size≤B
  | .pair p q => p.size≤B ∧ q.size≤B

theorem WidthFits.cell_bound {B h} (hw : WidthFits B h) (c : Cell) (hc : c∈h) :
    c.bits≤2*B+3 := by
  have hh := hw c hc
  cases c <;> simp only [Cell.bits] at *
  · omega
  · omega

theorem widthFits_of_bits (h : Heap) : WidthFits (bits h) h := by
  intro c hc
  have hb := cell_bits_le hc
  cases c <;> simp only [Cell.bits] at hb ⊢
  · omega
  · omega

theorem Growth.widthFits {h h' t B} (hg : Growth h h' t) (hw : WidthFits B h)
    (hroom : h.length+t≤B) : WidthFits B h' := by
  have hlen := hg.length_bound
  obtain ⟨extra,rfl,_,hf⟩ := hg
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hw c hc
  · have hh := hf c hc
    cases c with
    | atom n => exact hh.trans (by omega)
    | pair p q =>
      exact ⟨(pointer_size_le_self p).trans (hh.1.trans (by omega)),
        (pointer_size_le_self q).trans (hh.2.trans (by omega))⟩

def accessBudget (B : Nat) : Nat :=
  (B+1)*(2*B+3)+(B+1)*(indexTariff B+5)+2*B+5

def overhead (B : Nat) : Nat := 4*accessBudget B+indexTariff B+2*B+12

theorem accessBudget_positive (B : Nat) : 1≤accessBudget B := by unfold accessBudget; omega

theorem read_cost_uniform (B : Nat) (h : Heap) (p : Nat)
    (hw : WidthFits B h) (hl : h.length≤B) (hp : p≤h.length) :
    (read h p).2≤accessBudget B := by
  cases p with
  | zero => simpa [read] using accessBudget_positive B
  | succ p =>
    have ht := readAt_cost_bound h p
    have hb := bits_le_of_width h (2*B+3) (fun c hc => hw.cell_bound c hc)
    have hs := indexTariff_mono (show p≤B by omega)
    have hm := Nat.mul_le_mul (show h.length+1≤B+1 by omega)
      (show indexTariff p+3≤ indexTariff B+5 by omega)
    have hm2 := Nat.mul_le_mul_right (2*B+3) hl
    simp only [read]
    unfold accessBudget
    nlinarith

theorem allocate_cost_uniform (B : Nat) (h : Heap) (c : Cell)
    (hw : WidthFits B h) (hl : h.length+1≤B) (hc : c.bits≤2*B+3) :
    (allocate h c).cost≤accessBudget B := by
  have ht := allocate_cost_bound h c
  have hb := bits_le_of_width h (2*B+3) (fun d hd => hw.cell_bound d hd)
  have hs := indexTariff_mono hl
  have hm := Nat.mul_le_mul (show h.length+1≤B+1 by omega)
    (show indexTariff (h.length+1)+4≤ indexTariff B+5 by omega)
  have hm2 := Nat.mul_le_mul_right (2*B+3) (show h.length≤B by omega)
  unfold accessBudget
  nlinarith

end SmallDiameterColoring.CommonMemory14
