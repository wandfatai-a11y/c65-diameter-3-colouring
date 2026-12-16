import SmallDiameterColoring.C65GainAtomsRAM20
import SmallDiameterColoring.C65GainTargetSource21

namespace SmallDiameterColoring.D3C65.Gain.Control21
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 SIM14.Arithmetic Physical19 Physical20
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def canonicalDomains21 {n : Nat} (s : Flat19 n) : State n :=
  (atoms n).filter (fun ua=>decide (ua∈s.domains))

theorem canonical_domains_source21 {n : Nat} (s : Flat19 n) :
    canonicalDomains21 s=encodedState (decode19 s) := by
  unfold canonicalDomains21 encodedState encode
  apply List.filter_congr
  intro ua member
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq,sem] using (decode_dom19 s ua.1 ua.2).symm)

def canonicalFlat21 {n : Nat} (s : Flat19 n) : Flat19 n := {s with domains:=canonicalDomains21 s}

theorem canonical_flat_source21 {n : Nat} (s : Flat19 n) : decode19 (canonicalFlat21 s)=decode19 s := by
  apply Storage18.instance_fields_ext18
  · funext u
    ext c
    simp only [decode19,canonicalFlat21,Finset.mem_filter,Finset.mem_univ,true_and,
      canonical_domains_source21,encodedState_sem,decode_dom19]
  · rfl

theorem canonical_flat_shape21 {n : Nat} (s : Flat19 n) :
    (canonicalFlat21 s).domains.length≤3*n ∧ (canonicalFlat21 s).tables=s.tables ∧
      (canonicalFlat21 s).domains.Nodup := by
  change (canonicalDomains21 s).length≤3*n ∧ s.tables=s.tables ∧ (canonicalDomains21 s).Nodup
  rw [canonical_domains_source21]
  exact ⟨encodedState_length _,rfl,encodedState_nodup _⟩

def canonicalMemberBody21 : Expr := .call 0 [.var 0,.var 1]
def canonicalFilterBody21 : Expr := filterLoopBody 13011 13010
-- [n,raw domains]. All3n possible atoms are generated and tested physically.
def canonicalDomainsBody21 : Expr := .letE (.call 9637 [.var 0]) (.call 13011 [.var 0,.var 2])
def canonicalDomainsEntries21 : Program :=
  [(13010,canonicalMemberBody21),(13011,canonicalFilterBody21),(13012,canonicalDomainsBody21)]
def canonicalDomainsProgram21 : Program := atomsProgram20++canonicalDomainsEntries21

def canonicalMemberFactor21 (P : Program) (n L : Nat) : Nat := memFactor P (n+3)*(L+1)+P.length+20

theorem canonical_member_execution21 {n : Nat} (P : Program) (code:lookup P 0=some memPairBody)
    (s : State n) (q : Fin n×Color) :
    BoundedRun P [pairVal (indexPair q),stateVal s] canonicalMemberBody21
      (boolVal (decide (q∈s))) (canonicalMemberFactor21 P n s.length) := by
  obtain ⟨t,ev,cost⟩:=memPair_body_execution P code (indexPair q) (s.map indexPair) (n+3)
    (by have hv:=q.1.isLt;have hc:=q.2.isLt;simp only [indexPair];omega)
    (by
      intro z hz
      obtain ⟨p,_,rfl⟩:=List.mem_map.mp hz
      have hv:=p.1.isLt;have hc:=p.2.isLt
      simp only [indexPair]
      omega)
  rw [memC_indexPair] at ev cost
  rw [memC_result] at ev
  have memberRun:Eval P [pairVal (indexPair q),stateVal s] memPairBody (boolVal (decide (q∈s))) t := by
    by_cases h:q∈s <;> simpa [stateVal,h] using ev
  have args:Evals P [pairVal (indexPair q),stateVal s] [.var 0,.var 1]
      [pairVal (indexPair q),stateVal s] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have paid:=cost.trans (Nat.mul_le_mul_left _ (memC_bound q s))
  refine ⟨6+t+P.length+1,Eval.call args code memberRun,?_⟩
  unfold canonicalMemberFactor21
  omega

def canonicalDomainsFee21 (n L : Nat) : Nat :=
  (canonicalDomainsProgram21.length+1)*(rangeTime atomsProgram20 n+atomsTime20 atomsProgram20 n+2*atomsProgram20.length+9)+
    loopFactor canonicalDomainsProgram21 (canonicalMemberFactor21 canonicalDomainsProgram21 n L)*(15*n+1)+
    2*canonicalDomainsProgram21.length+100

theorem canonical_domains_execution21 {n : Nat} (s : Flat19 n) :
    BoundedRun canonicalDomainsProgram21 [.nat n,stateVal s.domains] canonicalDomainsBody21
      (stateVal (canonicalDomains21 s)) (canonicalDomainsFee21 n s.domains.length) := by
  let P:=canonicalDomainsProgram21
  let f:=fun q:Fin n×Color => (decide (q∈s.domains),1)
  obtain ⟨tg,gen,genCost⟩:=eval_append20 canonicalDomainsEntries21 (atoms_execution20 n)
  have each:∀q∈atoms n,BoundedRun P [pairVal (indexPair q),stateVal s.domains] canonicalMemberBody21
      (boolVal (f q).1) (canonicalMemberFactor21 P n s.domains.length*(f q).2) := by
    intro q hq
    simpa only [f,Nat.mul_one] using canonical_member_execution21 P rfl s.domains q
  obtain ⟨tf,filtered,filterCost⟩:=filter_loop_execution P 13011 13010 canonicalMemberBody21 rfl rfl
    (fun q:Fin n×Color=>pairVal (indexPair q)) f (atoms n) (stateVal s.domains)
    (canonicalMemberFactor21 P n s.domains.length) each
  have count:=Costed.filterM_bound f (atoms n) 1 (by intros;exact Nat.le_refl 1)
  rw [atoms_length] at count
  have cb:(Costed.filterM f (atoms n)).2≤15*n+1 := by nlinarith
  have paid:=filterCost.trans (Nat.mul_le_mul_left _ cb)
  let env0:=[Value.nat n,stateVal s.domains]
  let env1:=stateVal (atoms n)::env0
  have gArgs:Evals P env0 [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have filterArgs:Evals P env1 [.var 0,.var 2] [stateVal (atoms n),stateVal s.domains] 7 := by
    simpa only [stateVal,pairsVal,List.map_map,Function.comp_def] using
      Evals.cons (Eval.var (p:=P) (env:=env1) (i:=0) rfl)
        (Evals.cons (Eval.var (p:=P) (env:=env1) (i:=2) rfl) (Evals.nil _))
  have filterSource: listVal ((Costed.filterM f (atoms n)).1.map (fun q=>pairVal (indexPair q)))=
      stateVal (canonicalDomains21 s) := by
    simp only [Costed.filterM_value,f,stateVal,pairsVal,canonicalDomains21,List.map_map,Function.comp_def]
  rw [filterSource] at filtered
  have atomsValue:listVal ((atoms n).map (fun q=>pairVal (indexPair q)))=stateVal (atoms n) := by
    simp only [stateVal,pairsVal,List.map_map,Function.comp_def]
  rw [atomsValue] at filtered
  have run:=Eval.letE (Eval.call gArgs (show lookup P 9637=some atomsBody20 from rfl) gen)
    (Eval.call filterArgs (show lookup P 13011=some canonicalFilterBody21 from rfl) filtered)
  refine ⟨(3+tg+P.length+1)+(7+tf+P.length+1)+1,?_,?_⟩
  · simpa only [canonicalDomainsBody21,env0,env1] using run
  · unfold canonicalDomainsFee21
    change tg≤(P.length+1)*(rangeTime atomsProgram20 n+atomsTime20 atomsProgram20 n+2*atomsProgram20.length+9) at genCost
    change _≤(P.length+1)*(rangeTime atomsProgram20 n+atomsTime20 atomsProgram20 n+2*atomsProgram20.length+9)+
      loopFactor P (canonicalMemberFactor21 P n s.domains.length)*(15*n+1)+2*P.length+100
    omega

end SmallDiameterColoring.D3C65.Gain.Control21
