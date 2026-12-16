import SmallDiameterColoring.C65GainClosure17
import SmallDiameterColoring.SATDataEval13

namespace SmallDiameterColoring.D3C65.Gain

def shortLists {n : Nat} (I : Instance n) : Prop := ∀u,I.dom u≠Finset.univ

def domainView {n : Nat} (I : Instance n) (u : Fin n) : TwoSAT.Domain :=
  TwoSAT.view (encodedState I) u

theorem domainView_spec {n : Nat} (I : Instance n) (short : shortLists I)
    (u : Fin n) (a : Color) : TwoSAT.contains (domainView I u) a ↔ a∈I.dom u :=
  (TwoSAT.view_spec (encodedState I) u (fun h => short u ((encodedState_ternary I u).mp h)) a).trans
    (encodedState_sem I u a)

private theorem contains_nonempty (d : TwoSAT.Domain) (a : Color) (h : TwoSAT.contains d a) :
    TwoSAT.nonempty d=true := by cases d <;> simp_all [TwoSAT.contains,TwoSAT.nonempty]

theorem domainView_nonempty {n : Nat} (I : Instance n) (short : shortLists I)
    (nonempty : ∀u,(I.dom u).Nonempty) (u : Fin n) : TwoSAT.nonempty (domainView I u)=true := by
  obtain ⟨a,ha⟩ := nonempty u
  exact contains_nonempty _ a ((domainView_spec I short u a).mpr ha)

def clauseOfMove {n : Nat} (I : Instance n) (m : ClosureMove n) : TwoSAT.Clause n :=
  (TwoSAT.avoid (domainView I m.1) m.1 m.2.1,
    TwoSAT.avoid (domainView I m.2.2.1) m.2.2.1 m.2.2.2)

def reduceGain {n : Nat} (I : Instance n) : TwoSAT.Formula n :=
  (closureMoves n).filterMap (fun m =>
    if (m.2.1,m.2.2.2)∈I.forbidden m.1 m.2.2.1 then some (clauseOfMove I m) else none)

theorem reduceGain_length {n : Nat} (I : Instance n) : (reduceGain I).length≤9*n*n :=
  (List.length_filterMap_le _ _).trans (closureMoves_length n).le

theorem reduceGain_clause {n : Nat} (I : Instance n) (u v : Fin n) (a b : Color)
    (h : (a,b)∈I.forbidden u v) : clauseOfMove I (u,a,v,b)∈reduceGain I := by
  apply List.mem_filterMap.mpr
  exact ⟨(u,a,v,b),closureMoves_complete _,by simp only [if_pos h]⟩

def decodeTerminal {n : Nat} (I : Instance n) (a : TwoSAT.Assignment n) : Fin n → Color :=
  fun u => TwoSAT.decode (domainView I u) (a u)

theorem reduceGain_sound {n : Nat} (I : Instance n) (short : shortLists I)
    (nonempty : ∀u,(I.dom u).Nonempty) (a : TwoSAT.Assignment n)
    (sat : TwoSAT.Satisfies a (reduceGain I)) : Models I (decodeTerminal I a) := by
  have hn := domainView_nonempty I short nonempty
  refine ⟨fun u => (domainView_spec I short u _).mp (TwoSAT.decode_member _ _ (hn u)),?_⟩
  intro u v bad
  have cl := sat _ (reduceGain_clause I u v (decodeTerminal I a u) (decodeTerminal I a v) bad)
  rcases cl with left | right
  · exact ((TwoSAT.avoid_spec _ u _ a (hn u)).mp left) rfl
  · exact ((TwoSAT.avoid_spec _ v _ a (hn v)).mp right) rfl

def encodeTerminal {n : Nat} (I : Instance n) (c : Fin n → Color) : TwoSAT.Assignment n :=
  fun u => TwoSAT.encodeValue (domainView I u) (c u)

theorem terminal_encode_decode {n : Nat} (I : Instance n) (short : shortLists I)
    (c : Fin n → Color) (hc : Models I c) : decodeTerminal I (encodeTerminal I c)=c := by
  funext u
  exact TwoSAT.decode_encode _ _ ((domainView_spec I short u _).mpr (hc.1 u))

theorem reduceGain_complete {n : Nat} (I : Instance n) (short : shortLists I)
    (c : Fin n → Color) (hc : Models I c) : TwoSAT.Satisfies (encodeTerminal I c) (reduceGain I) := by
  have ne : ∀u,(I.dom u).Nonempty := fun u => ⟨c u,hc.1 u⟩
  have hn := domainView_nonempty I short ne
  have decode := congrFun (terminal_encode_decode I short c hc)
  intro cl hcl
  obtain ⟨m,hm,he⟩ := List.mem_filterMap.mp hcl
  split_ifs at he with bad
  · have clEq := Option.some.inj he
    subst cl
    by_cases left : c m.1=m.2.1
    · apply Or.inr
      apply (TwoSAT.avoid_spec _ _ _ _ (hn m.2.2.1)).mpr
      change decodeTerminal I (encodeTerminal I c) m.2.2.1≠m.2.2.2
      rw [decode]
      intro right
      exact hc.2 m.1 m.2.2.1 (by simpa only [left,right] using bad)
    · apply Or.inl
      apply (TwoSAT.avoid_spec _ _ _ _ (hn m.1)).mpr
      change decodeTerminal I (encodeTerminal I c) m.1≠m.2.1
      rwa [decode]

theorem reduceGain_equisat {n : Nat} (I : Instance n) (short : shortLists I)
    (nonempty : ∀u,(I.dom u).Nonempty) :
    (∃a,TwoSAT.Satisfies a (reduceGain I)) ↔ ∃c,Models I c :=
  ⟨fun ⟨a,ha⟩ => ⟨_,reduceGain_sound I short nonempty a ha⟩,
    fun ⟨c,hc⟩ => ⟨_,reduceGain_complete I short c hc⟩⟩

-- Only the SAT kernel's existing counter is composed here. Input-table reads,
-- reduction construction and final materialization are separate obligations.
def terminalSATC {n : Nat} (I : Instance n) : Costed.Run (Option (TwoSAT.AssignmentData n)) :=
  let canonical := TwoSAT.canonicalC (reduceGain I)
  let answer := TwoSAT.solveFirstOrderC n canonical.1
  (answer.1,canonical.2+answer.2+1)

theorem terminalSATC_value {n : Nat} (I : Instance n) :
    (terminalSATC I).1.map (fun a => TwoSAT.eraseAssignment a.query)=
      TwoSAT.solve n (TwoSAT.canonical (reduceGain I)) := by
  dsimp only [terminalSATC]
  rw [TwoSAT.canonicalC_result]
  exact TwoSAT.solveFirstOrderC_value n (TwoSAT.canonical (reduceGain I))

theorem terminalSATC_cost {n : Nat} (I : Instance n) :
    (terminalSATC I).2≤50*(n+1)*(n+1)+(2+2*n)*(2+2*n)*(9*n*n+3)+
      (n+1)*TwoSAT.fullStage n (TwoSAT.widthBound n)+3 := by
  have canonical := TwoSAT.canonicalC_bound (reduceGain I)
  have solver := TwoSAT.solveFirstOrderC_polynomial n (TwoSAT.canonicalC (reduceGain I)).1
    (by rw [TwoSAT.canonicalC_result]; exact TwoSAT.canonical_length _)
  have len := reduceGain_length I
  have capped := Nat.mul_le_mul_left ((2+2*n)*(2+2*n)) (Nat.add_le_add_right len 3)
  dsimp only [terminalSATC]
  omega

theorem terminalSATC_polynomial {n : Nat} (I : Instance n) :
    (terminalSATC I).2≤100000000*(n+2)^9 := by
  apply (terminalSATC_cost I).trans
  unfold TwoSAT.fullStage TwoSAT.widthBound
  ring_nf
  omega

theorem terminalSATC_sound {n : Nat} (I : Instance n) (short : shortLists I)
    (nonempty : ∀u,(I.dom u).Nonempty) (a : TwoSAT.AssignmentData n)
    (ha : (terminalSATC I).1=some a) :
    Models I (decodeTerminal I (TwoSAT.eraseAssignment a.query)) := by
  have eq := terminalSATC_value I
  rw [ha] at eq
  have sat := (TwoSAT.solve_spec n (TwoSAT.canonical (reduceGain I))).1
    (TwoSAT.eraseAssignment a.query) eq.symm
  exact reduceGain_sound I short nonempty _ ((TwoSAT.canonical_sat _ _).mp sat)

theorem terminalSATC_unsat {n : Nat} (I : Instance n) (short : shortLists I)
    (ha : (terminalSATC I).1=none) : ¬∃c,Models I c := by
  have eq := terminalSATC_value I
  rw [ha] at eq
  have bad := (TwoSAT.solve_spec n (TwoSAT.canonical (reduceGain I))).2 eq.symm
  rintro ⟨c,hc⟩
  exact bad ⟨_,(TwoSAT.canonical_sat _ _).mpr (reduceGain_complete I short c hc)⟩

structure TerminalWitness (n : Nat) where
  colors : List Color
  length_eq : colors.length=n

def TerminalWitness.query {n : Nat} (w : TerminalWitness n) (u : Fin n) : Color :=
  w.colors.get ⟨u.val,by rw [w.length_eq]; exact u.isLt⟩

def materializedWitness {n : Nat} (I : Instance n) (a : TwoSAT.AssignmentData n) : TerminalWitness n :=
  ⟨List.ofFn (decodeTerminal I (TwoSAT.eraseAssignment a.query)),List.length_ofFn⟩

theorem materializedWitness_query {n : Nat} (I : Instance n) (a : TwoSAT.AssignmentData n) :
    (materializedWitness I a).query=decodeTerminal I (TwoSAT.eraseAssignment a.query) := by
  funext u
  simp [TerminalWitness.query,materializedWitness]

def terminal {n : Nat} (I : Instance n) : Option (TerminalWitness n) :=
  if rejected I=false then (terminalSATC I).1.map (materializedWitness I) else none

theorem terminal_sound {n : Nat} (I : Instance n) (short : shortLists I)
    (w : TerminalWitness n) (hw : terminal I=some w) : Models I w.query := by
  unfold terminal at hw
  split at hw
  · rename_i hr
    obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hw
    subst w
    rw [materializedWitness_query]
    exact terminalSATC_sound I short (not_rejected_nonempty I hr) a ha
  · contradiction

theorem terminal_unsat {n : Nat} (I : Instance n) (short : shortLists I)
    (hw : terminal I=none) : ¬∃c,Models I c := by
  by_cases hr : rejected I=false
  · apply terminalSATC_unsat I short
    exact Option.map_eq_none_iff.mp (by simpa only [terminal,if_pos hr] using hw)
  · have reject : rejected I=true := by cases h : rejected I <;> simp_all
    exact rejected_sound I reject

theorem terminal_complete {n : Nat} (I : Instance n) (short : shortLists I)
    (hc : ∃c,Models I c) : ∃w,terminal I=some w ∧ Models I w.query := by
  cases h : terminal I with
  | none => exact False.elim (terminal_unsat I short h hc)
  | some w => exact ⟨w,rfl,terminal_sound I short w h⟩

theorem terminal_empty {n : Nat} (I : Instance n) (u : Fin n) (empty : I.dom u=∅) : terminal I=none := by
  have h : rejected I=true := decide_eq_true ⟨u,empty⟩
  simp [terminal,h]

theorem shortLists_iff_zero {n : Nat} (I : Instance n) : shortLists I ↔ (ternarySet I).card=0 := by
  constructor
  · intro short
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro u hu
    exact short u (Finset.mem_filter.mp hu).2
  · intro zero u full
    have empty := Finset.card_eq_zero.mp zero
    have mem : u∈ternarySet I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,full⟩
    simpa only [empty,Finset.not_mem_empty] using mem

def decodeOutputC {n : Nat} (I : Instance n) (a : TwoSAT.AssignmentData n) : TwoSAT.ColoringC n :=
  fun u =>
    let d := TwoSAT.viewC (encodedState I) u
    let b := a.queryDataC u
    (TwoSAT.decode d.1 b.1,d.2+b.2+1)

theorem decodeOutputC_spec {n : Nat} (I : Instance n) (a : TwoSAT.AssignmentData n) (u : Fin n) :
    (decodeOutputC I a u).1=decodeTerminal I (TwoSAT.eraseAssignment a.query) u ∧
    (decodeOutputC I a u).2≤10*n+10 := by
  constructor
  · simp only [decodeOutputC,(TwoSAT.viewC_spec _ _).1,TwoSAT.AssignmentData.queryDataC_exact]
    rfl
  · have view := (TwoSAT.viewC_spec (encodedState I) u).2
    have state := encodedState_length I
    have query : (a.queryDataC u).2=u.val+1 := by
      rw [TwoSAT.AssignmentData.queryDataC_exact,TwoSAT.AssignmentData.query_cost]
    have vertex := u.isLt
    dsimp only [decodeOutputC]
    omega

def materializeOutputC {n : Nat} (I : Instance n) (a : TwoSAT.AssignmentData n) : Costed.Run (List Color) :=
  TwoSAT.materializeC (decodeOutputC I a)

theorem materializeOutputC_spec {n : Nat} (I : Instance n) (a : TwoSAT.AssignmentData n) :
    (materializeOutputC I a).1=(materializedWitness I a).colors ∧
    (materializeOutputC I a).2≤n*(10*n+14)+3 := by
  have spec := TwoSAT.materializeC_spec (decodeOutputC I a) (10*n+10)
    (fun u => (decodeOutputC_spec I a u).2)
  constructor
  · have same : TwoSAT.eraseColoring (decodeOutputC I a)=decodeTerminal I (TwoSAT.eraseAssignment a.query) :=
      funext (fun u => (decodeOutputC_spec I a u).1)
    change (TwoSAT.materializeC (decodeOutputC I a)).1=_
    rw [spec.1,same]
    simp only [materializedWitness,List.finRange,List.map_ofFn,Function.comp_def]
  · exact spec.2

end SmallDiameterColoring.D3C65.Gain
