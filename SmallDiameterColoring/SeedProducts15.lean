import SmallDiameterColoring.AffineProgram15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

def seedVal {p : Nat} (s : Sampling.Seed p) : Value := .pair (.nat s.1.val) (.nat s.2.val)
def doubleSeedVal {p : Nat} (s : Sampling.Seed p × Sampling.Seed p) : Value := .pair (seedVal s.1) (seedVal s.2)
def pairBody : Expr := .pair (.var 1) (.var 0)
def productRowBody : Expr := mapLoopBody 282 281
def productRowAdapterBody : Expr := .call 282 [.var 1,.var 0]
def productBody : Expr := flatLoopBody 284 283
def seedsBody : Expr := .letE (.call 101 [.var 0]) (.call 284 [.var 0,.var 0])
def doubleSeedsBody : Expr := .letE (.call 285 [.var 0]) (.call 284 [.var 0,.var 0])

def productFactor (P : Program) := loopFactor P (loopFactor P 4+P.length+7)
def seedsFactor (P : Program) (p : Nat) := rangeTime P p+productFactor P+2*P.length+11
def doubleSeedsFactor (P : Program) (p : Nat) := seedsFactor P p+productFactor P+2*P.length+11

theorem product_row_execution (P : Program) (h281 : lookup P 281=some pairBody)
    (h282 : lookup P 282=some productRowBody) (encA : α → Value) (encB : β → Value)
    (a : α) (xs : List β) :
    BoundedRun P [listVal (xs.map encB),encA a] productRowBody
      (listVal ((Costed.mapM (fun b => Costed.ret (a,b)) xs).1.map fun q => .pair (encA q.1) (encB q.2)))
      (loopFactor P 4*(Costed.mapM (fun b => Costed.ret (a,b)) xs).2) := by
  apply map_loop_execution P 282 281 pairBody h282 h281 encB
    (fun q : α×β => .pair (encA q.1) (encB q.2)) (fun b => Costed.ret (a,b)) xs (encA a) 4
  intro b hb
  exact ⟨4,Eval.pair (Eval.var rfl) (Eval.var rfl),le_rfl⟩

theorem product_row_adapter_execution (P : Program) (h281 : lookup P 281=some pairBody)
    (h282 : lookup P 282=some productRowBody) (encA : α → Value) (encB : β → Value)
    (a : α) (xs : List β) :
    BoundedRun P [encA a,listVal (xs.map encB)] productRowAdapterBody
      (listVal ((Costed.mapM (fun b => Costed.ret (a,b)) xs).1.map fun q => .pair (encA q.1) (encB q.2)))
      ((loopFactor P 4+P.length+7)*(Costed.mapM (fun b => Costed.ret (a,b)) xs).2) := by
  obtain ⟨t,ht,hT⟩ := product_row_execution P h281 h282 encA encB a xs
  have args : Evals P [encA a,listVal (xs.map encB)] [.var 1,.var 0] [listVal (xs.map encB),encA a] 6 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have hall := Eval.call args h282 ht
  refine ⟨6+t+P.length+1,hall,?_⟩
  have hpos : 1≤(Costed.mapM (fun b => Costed.ret (a,b)) xs).2 := by cases xs <;> simp only [Costed.mapM] <;> omega
  have hOver := Nat.mul_le_mul_left (P.length+7) hpos
  nlinarith

theorem product_body_execution (P : Program) (h100 : lookup P 100=some appendBody)
    (h281 : lookup P 281=some pairBody) (h282 : lookup P 282=some productRowBody)
    (h283 : lookup P 283=some productRowAdapterBody) (h284 : lookup P 284=some productBody)
    (encA : α → Value) (encB : β → Value) (xs : List α) (ys : List β) :
    BoundedRun P [listVal (xs.map encA),listVal (ys.map encB)] productBody
      (listVal ((Costed.flatMapM (fun a => Costed.mapM (fun b => Costed.ret (a,b)) ys) xs).1.map
        fun q => .pair (encA q.1) (encB q.2)))
      (productFactor P*(Costed.flatMapM (fun a => Costed.mapM (fun b => Costed.ret (a,b)) ys) xs).2) := by
  exact flat_loop_execution P 284 283 productRowAdapterBody h284 h283 h100 encA
    (fun q : α×β => .pair (encA q.1) (encB q.2))
    (fun a => Costed.mapM (fun b => Costed.ret (a,b)) ys) xs (listVal (ys.map encB))
    (loopFactor P 4+P.length+7) (by intro a ha; exact product_row_adapter_execution P h281 h282 encA encB a ys)

theorem seeds_source (p : Nat) :
    Sampling.seedsC p=
      ((Costed.flatMapM (fun b : Fin p => Costed.mapM (fun d => Costed.ret (b,d)) (List.finRange p)) (List.finRange p)).1,
       p+1+(Costed.flatMapM (fun b : Fin p => Costed.mapM (fun d => Costed.ret (b,d)) (List.finRange p)) (List.finRange p)).2+1) := by
  simp only [Sampling.seedsC,(Exec.ofFnC_spec _).1,(Exec.ofFnC_spec _).2]
  rfl

theorem seeds_body_execution (P : Program) (h100 : lookup P 100=some appendBody)
    (h101 : lookup P 101=some rangeBody) (h281 : lookup P 281=some pairBody)
    (h282 : lookup P 282=some productRowBody) (h283 : lookup P 283=some productRowAdapterBody)
    (h284 : lookup P 284=some productBody) (p : Nat) :
    BoundedRun P [.nat p] seedsBody (listVal ((Sampling.seedsC p).1.map seedVal))
      (seedsFactor P p*(Sampling.seedsC p).2) := by
  obtain ⟨t,ht,hT⟩ := product_body_execution P h100 h281 h282 h283 h284
    (fun v : Fin p => Value.nat v.val) (fun v : Fin p => Value.nat v.val) (List.finRange p) (List.finRange p)
  have hv : listVal ((List.finRange p).map fun v => Value.nat v.val)=natsVal (List.range p) := by
    have h := congrArg natsVal (List.map_coe_finRange p)
    simpa only [natsVal,List.map_map,Function.comp_def] using h
  rw [hv] at ht
  have argsR : Evals P [.nat p] [.var 0] [.nat p] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have runR := Eval.call argsR h101 (range_body_execution P h100 h101 p)
  have argsP : Evals P [natsVal (List.range p),.nat p] [.var 0,.var 0]
      [natsVal (List.range p),natsVal (List.range p)] 5 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runP := Eval.call argsP h284 ht
  have hall := Eval.letE runR runP
  refine ⟨3+rangeTime P p+P.length+1+(5+t+P.length+1)+1,?_,?_⟩
  · simpa only [seedsBody,seeds_source,seedVal] using hall
  · rw [seeds_source]
    unfold seedsFactor
    nlinarith

theorem double_seeds_body_execution (P : Program) (h100 : lookup P 100=some appendBody)
    (h101 : lookup P 101=some rangeBody) (h281 : lookup P 281=some pairBody)
    (h282 : lookup P 282=some productRowBody) (h283 : lookup P 283=some productRowAdapterBody)
    (h284 : lookup P 284=some productBody) (h285 : lookup P 285=some seedsBody) (p : Nat) :
    BoundedRun P [.nat p] doubleSeedsBody (listVal ((Sampling.doubleSeedsC p).1.map doubleSeedVal))
      (doubleSeedsFactor P p*(Sampling.doubleSeedsC p).2) := by
  obtain ⟨ts,hs,hS⟩ := seeds_body_execution P h100 h101 h281 h282 h283 h284 p
  obtain ⟨tp,hp,hP⟩ := product_body_execution P h100 h281 h282 h283 h284 seedVal seedVal
    (Sampling.seedsC p).1 (Sampling.seedsC p).1
  have argsS : Evals P [.nat p] [.var 0] [.nat p] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have runS := Eval.call argsS h285 hs
  have argsP : Evals P [listVal ((Sampling.seedsC p).1.map seedVal),.nat p] [.var 0,.var 0]
      [listVal ((Sampling.seedsC p).1.map seedVal),listVal ((Sampling.seedsC p).1.map seedVal)] 5 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _))
  have runP := Eval.call argsP h284 hp
  have hall := Eval.letE runS runP
  refine ⟨3+ts+P.length+1+(5+tp+P.length+1)+1,?_,?_⟩
  · simpa only [doubleSeedsBody,Sampling.doubleSeedsC,doubleSeedVal] using hall
  · have hSF : seedsFactor P p≤doubleSeedsFactor P p := by unfold doubleSeedsFactor; omega
    have hPF : productFactor P≤doubleSeedsFactor P p := by unfold doubleSeedsFactor; omega
    have hS' := hS.trans (Nat.mul_le_mul_right (Sampling.seedsC p).2 hSF)
    have hP' := hP.trans (Nat.mul_le_mul_right
      (Costed.flatMapM (fun a : Sampling.Seed p => Costed.mapM (fun b => Costed.ret (a,b)) (Sampling.seedsC p).1) (Sampling.seedsC p).1).2 hPF)
    have hOver : 2*P.length+11≤doubleSeedsFactor P p := by unfold doubleSeedsFactor; omega
    simp only [Sampling.doubleSeedsC]
    nlinarith

theorem doubleSeedsFactor_polynomial (P : Program) (p : Nat) :
    doubleSeedsFactor P p≤1000000*(P.length+1)*(p+5)^5 := by
  have hr := rangeTime_bound P p
  unfold doubleSeedsFactor seedsFactor productFactor loopFactor
  unfold scalarCeiling at hr
  ring_nf at hr ⊢
  omega

end SmallDiameterColoring.SIM14.Family15
