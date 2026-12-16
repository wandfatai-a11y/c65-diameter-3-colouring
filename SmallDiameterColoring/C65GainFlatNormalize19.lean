import SmallDiameterColoring.C65GainFlatClosure19

namespace SmallDiameterColoring.D3C65.Gain.Physical19
open Exec

def normalizeDomainsC19 {n : Nat} (s : Flat19 n) : State n → State n × Nat
  | [] => ([],1)
  | p::ps =>
    let q := tableQueryC19 s p.1 p.1 p.2 p.2
    let tail := normalizeDomainsC19 s ps
    (if q.1 then tail.1 else p::tail.1,q.2+tail.2+10)

theorem normalizeDomains_result19 {n : Nat} (s : Flat19 n) (xs : State n) :
    (normalizeDomainsC19 s xs).1=xs.filter (fun p => decide ((atomKey19 p.1 p.2,atomKey19 p.1 p.2)∉s.tables)) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [normalizeDomainsC19,tableQueryC19,memC_result,ih,List.filter_cons]
    by_cases h : (atomKey19 p.1 p.2,atomKey19 p.1 p.2)∈s.tables <;> simp [h]

theorem normalizeDomains_cost19 {n : Nat} (s : Flat19 n) (xs : State n) :
    (normalizeDomainsC19 s xs).2≤xs.length*(s.tables.length+11)+1 := by
  induction xs with
  | nil => simp [normalizeDomainsC19]
  | cons p ps ih =>
    have query := memC_bound (atomKey19 p.1 p.2,atomKey19 p.1 p.2) s.tables
    dsimp only [normalizeDomainsC19,tableQueryC19]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def normalizeC19 {n : Nat} (s : Flat19 n) : Flat19 n × Nat :=
  let result := normalizeDomainsC19 s s.domains
  ({s with domains := result.1},result.2+4)

theorem normalize_result19 {n : Nat} (s : Flat19 n) :
    decode19 (normalizeC19 s).1=normalizeLoops (decode19 s) := by
  apply Storage18.instance_fields_ext18
  · funext u
    ext c
    simp only [decode19,normalizeC19,normalizeLoops,restrict,Finset.mem_filter,
      Finset.mem_univ,true_and,sem,normalizeDomains_result19,List.mem_filter,decide_eq_true_eq]
  · rfl

theorem normalize_shape19 {n : Nat} (s : Flat19 n) :
    (normalizeC19 s).1.domains.length≤s.domains.length ∧ (normalizeC19 s).1.tables=s.tables := by
  refine ⟨?_,rfl⟩
  change (normalizeDomainsC19 s s.domains).1.length≤_
  rw [normalizeDomains_result19]
  exact List.length_filter_le _ _

def closeC19 {n : Nat} (s : Flat19 n) : Flat19 n × Nat :=
  let normalized := normalizeC19 s
  let closed := closeRawC19 normalized.1
  (closed.1,normalized.2+closed.2+4)

theorem close_result19 {n : Nat} (s : Flat19 n) :
    decode19 (closeC19 s).1=close (decode19 s) := by
  dsimp only [closeC19]
  rw [closeRaw_result19,normalize_result19]
  rfl

theorem rawRound_mono19 (n L L' T : Nat) (le : L'≤L) : rawRound19 n L' T≤rawRound19 n L T := by
  unfold rawRound19
  have scaled := Nat.mul_le_mul_left (9*n*n) (show 4*L'+T+46≤4*L+T+46 by omega)
  omega

theorem close_cost19 {n : Nat} (s : Flat19 n) :
    (closeC19 s).2≤s.domains.length*(s.tables.length+11)+9+
      (s.domains.length+1)*rawRound19 n s.domains.length s.tables.length := by
  have normalized := normalizeDomains_cost19 s s.domains
  have shape := normalize_shape19 s
  have raw := closeRaw_cost19 (normalizeC19 s).1
  rw [shape.2] at raw
  have round := rawRound_mono19 n s.domains.length (normalizeC19 s).1.domains.length s.tables.length shape.1
  have scaled := raw.trans (Nat.mul_le_mul (by omega : (normalizeC19 s).1.domains.length+1≤s.domains.length+1) round)
  change (normalizeC19 s).2+(closeRawC19 (normalizeC19 s).1).2+4≤_
  have normalizeCost : (normalizeC19 s).2≤s.domains.length*(s.tables.length+11)+5 := by
    change (normalizeDomainsC19 s s.domains).2+4≤_
    omega
  omega

theorem close_polynomial19 {n : Nat} (s : Flat19 n)
    (hl : s.domains.length≤3*n) (ht : s.tables.length≤9*n*n) :
    (closeC19 s).2≤100000*(n+3)^5 := by
  have cost := close_cost19 s
  have query : s.domains.length*(s.tables.length+11)≤(3*n)*(9*n*n+11) := Nat.mul_le_mul hl (by omega)
  have rounds := rawRound_mono19 n (3*n) s.domains.length s.tables.length hl
  have tables : rawRound19 n (3*n) s.tables.length≤rawRound19 n (3*n) (9*n*n) := by
    unfold rawRound19
    have scaled := Nat.mul_le_mul_left (9*n*n) (show 4*(3*n)+s.tables.length+46≤4*(3*n)+9*n*n+46 by omega)
    omega
  have paid := Nat.mul_le_mul (by omega : s.domains.length+1≤3*n+1) (rounds.trans tables)
  have numerical : (3*n)*(9*n*n+11)+9+(3*n+1)*rawRound19 n (3*n) (9*n*n)≤100000*(n+3)^5 := by
    unfold rawRound19
    ring_nf
    omega
  omega

def storedClose19 {n : Nat} (s : Storage18.Stored18 n) : Storage18.Stored18 n :=
  Storage18.materialize18 (decode19 (closeC19 (flattenStored19 s)).1)

theorem storedClose_source19 {n : Nat} (s : Storage18.Stored18 n) :
    Storage18.decode18 (storedClose19 s)=close (Storage18.decode18 s) := by
  rw [storedClose19,Storage18.materialized_instance18,close_result19,flattenStored_decode19]

end SmallDiameterColoring.D3C65.Gain.Physical19
