import SmallDiameterColoring.Cost
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

namespace SmallDiameterColoring
namespace BinaryEquality10

inductive Control where
  | compare
  | accept
  | reject
  deriving DecidableEq, Fintype

-- There is no unbounded register or host-function field in the control.
structure Config where
  control : Control
  left : List Bool
  right : List Bool
  deriving DecidableEq

def sameBit : Bool → Bool → Bool
  | false,false => true
  | true,true => true
  | _,_ => false

theorem sameBit_spec (a b : Bool) : sameBit a b=decide (a=b) := by
  cases a <;> cases b <;> rfl

-- One transition inspects at most the top bit of each of two stacks.
-- A suffix is shared as the next stack; no string is copied by the transition.
def step : Config → Option Config
  | ⟨.accept,_,_⟩ => none
  | ⟨.reject,_,_⟩ => none
  | ⟨.compare,[],[]⟩ => some ⟨.accept,[],[]⟩
  | ⟨.compare,[],b::bs⟩ => some ⟨.reject,[],b::bs⟩
  | ⟨.compare,a::as,[]⟩ => some ⟨.reject,a::as,[]⟩
  | ⟨.compare,a::as,b::bs⟩ =>
      if sameBit a b then some ⟨.compare,as,bs⟩ else some ⟨.reject,as,bs⟩

def answer (cfg : Config) : Bool :=
  match cfg.control with
  | .accept => true
  | _ => false

def initial (left right : List Bool) : Config := ⟨.compare,left,right⟩

inductive Steps : Nat → Config → Config → Prop where
  | refl (cfg : Config) : Steps 0 cfg cfg
  | next {n : Nat} {a b c : Config} : step a=some b → Steps n b c → Steps (n+1) a c

-- This reference evaluator is accompanied below by a witness of real steps.
def run : List Bool → List Bool → Config × Nat
  | [],[] => (⟨.accept,[],[]⟩,1)
  | [],b::bs => (⟨.reject,[],b::bs⟩,1)
  | a::as,[] => (⟨.reject,a::as,[]⟩,1)
  | a::as,b::bs =>
      if sameBit a b then let q := run as bs; (q.1,q.2+1)
      else (⟨.reject,as,bs⟩,1)

theorem step_local (cfg next : Config) (h : step cfg=some next) :
    (next.left=cfg.left ∨ next.left=cfg.left.tail) ∧
    (next.right=cfg.right ∨ next.right=cfg.right.tail) := by
  rcases cfg with ⟨control,left,right⟩
  cases control with
  | accept => simp [step] at h
  | reject => simp [step] at h
  | compare =>
    cases left with
    | nil =>
      cases right with
      | nil => cases h; simp
      | cons b bs => cases h; simp
    | cons a as =>
      cases right with
      | nil => cases h; simp
      | cons b bs =>
        simp only [step] at h
        split at h <;> cases h <;> simp

theorem step_deterministic (cfg a b : Config) (ha : step cfg=some a) (hb : step cfg=some b) :
    a=b := Option.some.inj (ha.symm.trans hb)

-- The next control choice cannot inspect any unconsumed suffix.
theorem step_reads_heads (cfg other : Config)
    (hc : cfg.control=other.control)
    (hl : cfg.left.head?=other.left.head?) (hr : cfg.right.head?=other.right.head?) :
    (step cfg).map Config.control=(step other).map Config.control := by
  rcases cfg with ⟨control,left,right⟩
  rcases other with ⟨otherControl,otherLeft,otherRight⟩
  simp only at hc hl hr
  subst otherControl
  cases control <;> cases left <;> cases otherLeft <;> cases right <;> cases otherRight <;>
    simp_all [step]
  split <;> rfl

theorem run_steps (left right : List Bool) :
    Steps (run left right).2 (initial left right) (run left right).1 := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact Steps.next rfl (Steps.refl _)
    | cons b bs => exact Steps.next rfl (Steps.refl _)
  | cons a as ih =>
    cases right with
    | nil => exact Steps.next rfl (Steps.refl _)
    | cons b bs =>
      by_cases h : sameBit a b=true
      · simp only [run,h,ite_true]
        exact Steps.next (by simp only [initial,step,h,ite_true]) (ih bs)
      · simp only [run,h,ite_false,Bool.false_eq_true]
        exact Steps.next (by simp only [initial,step,h,ite_false,Bool.false_eq_true]) (Steps.refl _)

theorem run_halts (left right : List Bool) : step (run left right).1=none := by
  induction left generalizing right with
  | nil => cases right <;> rfl
  | cons a as ih =>
    cases right with
    | nil => rfl
    | cons b bs =>
      by_cases h : sameBit a b=true <;> simp only [run,h,ite_true,ite_false]
      · exact ih bs
      · rfl

theorem run_value (left right : List Bool) :
    answer (run left right).1=decide (left=right) := by
  induction left generalizing right with
  | nil => cases right <;> simp [run,answer]
  | cons a as ih =>
    cases right with
    | nil => simp [run,answer]
    | cons b bs =>
      by_cases he : a=b
      · subst b
        simp [run,sameBit_spec,ih]
      · simp [run,sameBit_spec,he,answer]

theorem run_bound (left right : List Bool) :
    (run left right).2 ≤ min left.length right.length+1 := by
  induction left generalizing right with
  | nil => cases right <;> simp [run]
  | cons a as ih =>
    cases right with
    | nil => simp [run]
    | cons b bs =>
      by_cases h : sameBit a b=true <;> simp only [run,h,ite_true,ite_false]
      · have hi := ih bs
        simp only [List.length_cons]
        omega
      · simp

theorem terminating_comparison (left right : List Bool) :
    ∃ cfg : Config, ∃ steps : Nat,
      Steps steps (initial left right) cfg ∧ step cfg=none ∧
      answer cfg=decide (left=right) ∧ steps+1≤min left.length right.length+2 := by
  exact ⟨(run left right).1,(run left right).2,run_steps left right,run_halts left right,
    run_value left right,by have h := run_bound left right; omega⟩

-- A self-delimiting bit frame: 0 ends the field, 1 introduces one data bit.
def frame : List Bool → List Bool
  | [] => [false]
  | b::bs => true::b::frame bs

def unframe : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false::tail => some ([],tail)
  | true::[] => none
  | true::b::tail =>
      match unframe tail with
      | none => none
      | some (field,rest) => some (b::field,rest)

theorem unframe_frame (bits tail : List Bool) : unframe (frame bits++tail)=some (bits,tail) := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp only [frame,List.cons_append,unframe,ih]

def decodeNat : List Bool → Nat
  | [] => 0
  | b::bs => Nat.bit b (decodeNat bs)

theorem decodeNat_bits (n : Nat) : decodeNat n.bits=n := by
  induction n using Nat.binaryRec' with
  | z => simp [decodeNat]
  | f b n hb ih => simp only [Nat.bits_append_bit n b hb,decodeNat,ih]

theorem bits_injective : Function.Injective Nat.bits := by
  intro n m he
  have hh := congrArg decodeNat he
  simpa only [decodeNat_bits] using hh

def encodePair {n : Nat} (p : Fin n × Color) : List Bool :=
  frame p.1.val.bits ++ p.2.val.bits

theorem frame_length (bits : List Bool) : (frame bits).length=2*bits.length+1 := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp only [frame,List.length_cons,ih]; omega

theorem encodePair_length_bound {n : Nat} (p : Fin n × Color) :
    (encodePair p).length≤2*n.size+3 := by
  have hv := Nat.size_le_size (Nat.le_of_lt p.1.isLt)
  have hc : p.2.val.size≤2 := by
    apply Nat.size_le.mpr
    have hh := p.2.isLt
    norm_num
    omega
  simp only [encodePair,List.length_append,frame_length,Nat.size_eq_bits_len]
  omega

theorem encodePair_injective (n : Nat) : Function.Injective (@encodePair n) := by
  intro p q he
  have hf := congrArg unframe he
  simp only [encodePair,unframe_frame] at hf
  have hbits := Option.some.inj hf
  have hv : p.1=q.1 := Fin.ext (bits_injective (congrArg Prod.fst hbits))
  have hc : p.2=q.2 := Fin.ext (bits_injective (congrArg Prod.snd hbits))
  exact Prod.ext hv hc

theorem pair_comparison_value {n : Nat} (p q : Fin n × Color) :
    answer (run (encodePair p) (encodePair q)).1=decide (p=q) := by
  rw [run_value]
  simp only [(encodePair_injective n).eq_iff]

theorem pair_comparison_execution {n : Nat} (p q : Fin n × Color) :
    ∃ cfg : Config, ∃ steps : Nat,
      Steps steps (initial (encodePair p) (encodePair q)) cfg ∧ step cfg=none ∧
      answer cfg=decide (p=q) ∧
      steps+1≤min (encodePair p).length (encodePair q).length+2 := by
  obtain ⟨cfg,steps,hs,hhalt,hvalue,hbound⟩ := terminating_comparison (encodePair p) (encodePair q)
  exact ⟨cfg,steps,hs,hhalt,by simpa only [(encodePair_injective n).eq_iff] using hvalue,hbound⟩

theorem pair_comparison_binary_bound {n : Nat} (p q : Fin n × Color) :
    ∃ cfg : Config, ∃ steps : Nat,
      Steps steps (initial (encodePair p) (encodePair q)) cfg ∧ step cfg=none ∧
      answer cfg=decide (p=q) ∧ steps+1≤2*n.size+5 := by
  obtain ⟨cfg,steps,hs,hhalt,hvalue,hbound⟩ := pair_comparison_execution p q
  have hlength := encodePair_length_bound p
  exact ⟨cfg,steps,hs,hhalt,hvalue,by omega⟩

-- Exact replacement for the single equality test in this memC branch.
-- This is not a machine implementation of the recursive membership search.
theorem memC_branch_uses_comparison {n : Nat} (p q : Fin n × Color) (tail : List (Fin n × Color)) :
    (Exec.memC p (q::tail)).1 =
      if answer (run (encodePair p) (encodePair q)).1 then true else (Exec.memC p tail).1 := by
  rw [pair_comparison_value]
  by_cases he : p=q <;> simp [Exec.memC,he]

end BinaryEquality10
end SmallDiameterColoring
