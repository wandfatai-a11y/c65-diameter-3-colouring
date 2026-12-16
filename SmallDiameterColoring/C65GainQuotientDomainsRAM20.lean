import SmallDiameterColoring.C65GainAtomsRAM20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation SIM14.Catalog20 SIM14.Family15 Physical19 Reconstruction19
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def domainContext20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19) : Value :=
  .pair (.nat (k+1)) (.pair (.nat x.val) (.pair (.nat y.val)
    (.pair (tripleValue20 (paletteTriple20 p)) (.pair (stateVal s.domains) (pairsVal s.tables)))))

def domainAdapterBody20 : Expr := .call 9635
  [.fst (.var 1),.fst (.snd (.var 1)),.fst (.snd (.snd (.var 1))),.fst (.var 0),.snd (.var 0),
   .fst (.snd (.snd (.snd (.var 1)))),.fst (.snd (.snd (.snd (.snd (.var 1))))),
   .snd (.snd (.snd (.snd (.snd (.var 1)))))]

def quotientDomainsBody20 : Expr := .letE (.call 9637 [.var 0])
  (.call 9639 [.var 0,
    .pair (.bin .add (.var 1) (.lit 1)) (.pair (.var 2) (.pair (.var 3) (.pair (.var 4) (.pair (.var 5) (.var 6)))))])

def quotientDomainsExtra20 : Program :=
  [(9638,domainAdapterBody20),(9639,filterLoopBody 9639 9638),(9640,quotientDomainsBody20)]
def quotientDomainsProgram20 : Program := atomsProgram20++quotientDomainsExtra20
def domainAdapterFactor20 (n : Nat) : Nat :=
  (quotientDomainsProgram20.length+1)*1000000000000000000000000000000*(n+10)^12+quotientDomainsProgram20.length+100

theorem domain_adapter_execution20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19)
    (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1))
    (bound : ∀z∈s.tables,z.1≤3*(k+1)+3 ∧ z.2≤3*(k+1)+3) (ua : Fin k×Color) :
    BoundedRun quotientDomainsProgram20 [pairVal (indexPair ua),domainContext20 s x y p] domainAdapterBody20
      (boolVal (quotientDomainC19 s x y p ua).1)
      (domainAdapterFactor20 (k+1)*(quotientDomainC19 s x y p ua).2) := by
  let code:=quotientDomainsProgram20
  let env:=[pairVal (indexPair ua),domainContext20 s x y p]
  obtain ⟨tc,cell,cCost⟩:=quotient_domain_cell_execution20 s x y p hl ht bound ua.1 ua.2
  have preserve : PreservesLookup20 quotientDomainProgram20 code := by
    intro label body found
    exact append_preserves_lookup20 atomsProgram20 quotientDomainsExtra20 label body
      (append_preserves_lookup20 quotientDomainProgram20 atomsExtra20 label body found)
  obtain ⟨tu,lifted,uCost⟩:=eval_transport20 preserve cell
  have args : Evals code env
      [.fst (.var 1),.fst (.snd (.var 1)),.fst (.snd (.snd (.var 1))),.fst (.var 0),.snd (.var 0),
       .fst (.snd (.snd (.snd (.var 1)))),.fst (.snd (.snd (.snd (.snd (.var 1))))),
       .snd (.snd (.snd (.snd (.snd (.var 1)))))]
      [.nat (k+1),.nat x.val,.nat y.val,.nat ua.1.val,.nat ua.2.val,
        tripleValue20 (paletteTriple20 p),stateVal s.domains,pairsVal s.tables] 45 :=
    Evals.cons (Eval.fst (Eval.var rfl))
      (Evals.cons (Eval.fst (Eval.snd (Eval.var rfl)))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.var rfl))))
      (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.snd (Eval.var rfl))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))
      (Evals.cons (Eval.fst (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl))))))
      (Evals.cons (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.snd (Eval.var rfl)))))) (Evals.nil _))))))))
  have paid:=uCost.trans (Nat.mul_le_mul_left (code.length+1) (cCost.trans (quotient_domain_cell_polynomial20 s ht)))
  rw [←Nat.mul_assoc] at paid
  have positive : 0<(quotientDomainC19 s x y p ua).2 := by
    change 0<(Costed.allM (quotientUnaryC19 s x y p ua.1 ua.2) (List.finRange (k+1))).2+
      (Costed.allM (quotientInternalC19 s x y p ua.1 ua.2)
        ((List.finRange (k+1)).product (List.finRange (k+1)))).2+6
    omega
  have scalar : 45+tu+code.length+1≤domainAdapterFactor20 (k+1) := by
    unfold domainAdapterFactor20
    dsimp only [code] at *
    omega
  exact ⟨45+tu+code.length+1,Eval.call args (show lookup code 9635=some quotientDomainBody20 from rfl) lifted,
    scalar.trans (Nat.le_mul_of_pos_right _ positive)⟩

def quotientDomainsFee20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19) : Nat :=
  (quotientDomainsProgram20.length+1)*(Arithmetic.rangeTime atomsProgram20 k+atomsTime20 atomsProgram20 k+2*atomsProgram20.length+9)+
    loopFactor quotientDomainsProgram20 (domainAdapterFactor20 (k+1))*((quotientDomainsC19 s x y p).2+1)+
    scalarCost .add k 1+2*quotientDomainsProgram20.length+100

theorem quotient_domains_execution20 {k : Nat} (s : Flat19 (k+1)) (x y : Fin (k+1)) (p : PaletteWords19)
    (hl : s.domains.length≤3*(k+1)) (ht : s.tables.length≤9*(k+1)*(k+1))
    (bound : ∀z∈s.tables,z.1≤3*(k+1)+3 ∧ z.2≤3*(k+1)+3) :
    BoundedRun quotientDomainsProgram20 [.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,pairsVal s.tables]
      quotientDomainsBody20 (stateVal (quotientDomainsC19 s x y p).1) (quotientDomainsFee20 s x y p) := by
  let code:=quotientDomainsProgram20
  let env0:=[Value.nat k,.nat x.val,.nat y.val,tripleValue20 (paletteTriple20 p),stateVal s.domains,pairsVal s.tables]
  let env1:=stateVal (Exec.atoms k)::env0
  obtain ⟨tg,generated,gCost⟩:=eval_append20 quotientDomainsExtra20 (atoms_execution20 k)
  change tg≤(code.length+1)*(Arithmetic.rangeTime atomsProgram20 k+atomsTime20 atomsProgram20 k+2*atomsProgram20.length+9) at gCost
  have genArgs : Evals code env0 [.var 0] [.nat k] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have genCall:=Eval.call genArgs (show lookup code 9637=some atomsBody20 from rfl) generated
  obtain ⟨tf,filtered,fCost⟩:=filter_loop_execution code 9639 9638 domainAdapterBody20 rfl rfl
    (fun ua => pairVal (indexPair ua)) (quotientDomainC19 s x y p) (Exec.atoms k) (domainContext20 s x y p)
    (domainAdapterFactor20 (k+1)) (fun ua _ => domain_adapter_execution20 s x y p hl ht bound ua)
  have filterRun : Eval code [stateVal (Exec.atoms k),domainContext20 s x y p]
      (filterLoopBody 9639 9638) (stateVal (quotientDomainsC19 s x y p).1) tf := by
    simpa only [stateVal,pairsVal,List.map_map,Function.comp_def,quotientDomainsC19] using filtered
  have nextSize : Eval code env1 (.bin .add (.var 1) (.lit 1)) (.nat (k+1)) (4+scalarCost .add k 1) := by
    simpa only [evalOp,Nat.size_one] using Eval.bin .add (Eval.var (p:=code) (env:=env1) (i:=1) rfl) (Eval.lit env1 1)
  have context : Eval code env1
      (.pair (.bin .add (.var 1) (.lit 1)) (.pair (.var 2) (.pair (.var 3) (.pair (.var 4) (.pair (.var 5) (.var 6))))))
      (domainContext20 s x y p) (34+scalarCost .add k 1) := by
    convert Eval.pair nextSize (Eval.pair (Eval.var (p:=code) (env:=env1) (i:=2) rfl)
      (Eval.pair (Eval.var (p:=code) (env:=env1) (i:=3) rfl)
        (Eval.pair (Eval.var (p:=code) (env:=env1) (i:=4) rfl)
          (Eval.pair (Eval.var (p:=code) (env:=env1) (i:=5) rfl) (Eval.var (p:=code) (env:=env1) (i:=6) rfl))))) using 1 <;> omega
  have args : Evals code env1 [.var 0,
      .pair (.bin .add (.var 1) (.lit 1)) (.pair (.var 2) (.pair (.var 3) (.pair (.var 4) (.pair (.var 5) (.var 6)))))]
      [stateVal (Exec.atoms k),domainContext20 s x y p] (38+scalarCost .add k 1) := by
    convert Evals.cons (Eval.var (p:=code) (env:=env1) (i:=0) rfl) (Evals.cons context (Evals.nil _)) using 1 <;> omega
  have called:=Eval.call args (show lookup code 9639=some (filterLoopBody 9639 9638) from rfl) filterRun
  have paid:=fCost.trans (Nat.mul_le_mul_left _ (Nat.le_succ (quotientDomainsC19 s x y p).2))
  simp only [Nat.succ_eq_add_one] at paid
  refine ⟨(3+tg+code.length+1)+(38+scalarCost .add k 1+tf+code.length+1)+1,Eval.letE genCall called,?_⟩
  unfold quotientDomainsFee20
  dsimp only [code] at *
  omega

end SmallDiameterColoring.D3C65.Gain.Physical20
