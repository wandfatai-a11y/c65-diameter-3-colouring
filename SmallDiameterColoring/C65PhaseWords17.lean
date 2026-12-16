import SmallDiameterColoring.C65Potential17
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Finset.Image

namespace SmallDiameterColoring.D3C65.Phase

-- These codes count decision traces; the solver need not enumerate this
-- counting universe. False denotes short, true denotes long.
def longPositions : List Bool → List Nat
  | [] => []
  | false::xs => (longPositions xs).map Nat.succ
  | true::xs => 0::(longPositions xs).map Nat.succ

theorem positions_lt {xs : List Bool} {i : Nat} (hi : i∈longPositions xs) : i<xs.length := by
  induction xs generalizing i with
  | nil => simp [longPositions] at hi
  | cons bit xs ih =>
    cases bit
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have h := ih hj
      simp only [List.length_cons]
      omega
    · rcases List.mem_cons.mp hi with he|ht
      · subst i; simp
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
        have h := ih hj
        simp only [List.length_cons]
        omega

theorem trace_encoding_injective : Function.Injective (fun xs : List Bool => (xs.length,longPositions xs)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys he
    have hlen := congrArg Prod.fst he
    have hz : ys.length=0 := by simpa using hlen.symm
    exact (List.length_eq_zero.mp hz).symm
  | cons bit xs ih =>
    intro ys he
    cases ys with
    | nil => have h := congrArg Prod.fst he; simp at h
    | cons other ys =>
      have hlen : xs.length=ys.length := by
        have h := congrArg Prod.fst he
        simpa only [List.length_cons,Nat.add_right_cancel_iff] using h
      have hpos := congrArg Prod.snd he
      change longPositions (bit::xs)=longPositions (other::ys) at hpos
      cases bit <;> cases other
      · have tail : longPositions xs=longPositions ys :=
          (List.map_inj_right (fun _ _ h => Nat.succ.inj h)).mp hpos
        exact congrArg (List.cons false) (ih (Prod.ext hlen tail))
      · have hz : 0∈longPositions (true::ys) := by simp [longPositions]
        rw [←hpos] at hz
        simpa [longPositions] using hz
      · have hz : 0∈longPositions (true::xs) := by simp [longPositions]
        rw [hpos] at hz
        simpa [longPositions] using hz
      · have tails : (longPositions xs).map Nat.succ=(longPositions ys).map Nat.succ :=
          (List.cons.inj hpos).2
        have tail := (List.map_inj_right (fun _ _ h => Nat.succ.inj h)).mp tails
        exact congrArg (List.cons true) (ih (Prod.ext hlen tail))

def positionCodes (m : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => []::(List.range m).flatMap (fun i => (positionCodes m k).map (List.cons i))

theorem positionCodes_contains {m k : Nat} {xs : List Nat}
    (hlen : xs.length≤k) (bounds : ∀ i∈xs,i<m) : xs∈positionCodes m k := by
  induction k generalizing xs with
  | zero =>
    have h := List.length_eq_zero.mp (Nat.eq_zero_of_le_zero hlen)
    subst xs; simp [positionCodes]
  | succ k ih =>
    cases xs with
    | nil => simp [positionCodes]
    | cons i xs =>
      have tail := ih (by simpa using hlen) (by intro j hj; exact bounds j (by simp [hj]))
      simp only [positionCodes,List.mem_cons]
      right
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (bounds i (by simp)),
        List.mem_map.mpr ⟨xs,tail,rfl⟩⟩

theorem positionCodes_length (m k : Nat) : (positionCodes m k).length≤(m+1)^k := by
  induction k with
  | zero => simp [positionCodes]
  | succ k ih =>
    have count : ((List.range m).flatMap (fun i => (positionCodes m k).map (List.cons i))).length=
        m*(positionCodes m k).length := by
      rw [Exec.length_flatMap_const _ _ (positionCodes m k).length (by intro i hi; simp)]
      simp
    have pos : 1≤(m+1)^k := Nat.one_le_pow _ _ (by omega)
    simp only [positionCodes,List.length_cons,count,pow_succ]
    nlinarith [Nat.mul_le_mul_left m ih]

def traceCodes (m k : Nat) : List (Nat × List Nat) :=
  (List.range (m+1)).product (positionCodes m k)

theorem phase_trace_count (traces : Finset (List Bool)) (m k : Nat)
    (lengths : ∀ xs∈traces,xs.length≤m)
    (longs : ∀ xs∈traces,(longPositions xs).length≤k) : traces.card≤(m+1)^(k+1) := by
  have incl : traces.image (fun xs => (xs.length,longPositions xs)) ⊆ (traceCodes m k).toFinset := by
    intro c hc
    obtain ⟨xs,hx,rfl⟩ := Finset.mem_image.mp hc
    apply List.mem_toFinset.mpr
    apply List.mem_product.mpr
    refine ⟨List.mem_range.mpr (by have h := lengths xs hx; omega),?_⟩
    exact positionCodes_contains (longs xs hx)
      (fun i hi => (positions_lt hi).trans_le (lengths xs hx))
  calc
    traces.card = (traces.image (fun xs => (xs.length,longPositions xs))).card :=
      (Finset.card_image_of_injective _ trace_encoding_injective).symm
    _ ≤ (traceCodes m k).toFinset.card := Finset.card_le_card incl
    _ ≤ (traceCodes m k).length := List.toFinset_card_le _
    _ = (m+1)*(positionCodes m k).length := by
      change ((List.range (m+1)) ×ˢ (positionCodes m k)).length=_
      rw [List.length_product,List.length_range]
    _ ≤ (m+1)*(m+1)^k := Nat.mul_le_mul_left _ (positionCodes_length m k)
    _ = (m+1)^(k+1) := by rw [pow_succ,Nat.mul_comm]

-- Surviving long moves have positive paid loss; an additional final rejected
-- long alternative is counted separately, as required by L12.
theorem long_move_budget (m q longSurviving : Nat) (hq : 0<q)
    (loss : longSurviving*q≤m) : longSurviving+1≤m/q+1 := by
  have bound := (Nat.le_div_iff_mul_le hq).mpr loss
  omega

end SmallDiameterColoring.D3C65.Phase
