import SmallDiameterColoring.SeedProducts15

namespace SmallDiameterColoring.SIM14.Family15

open Propagation Arithmetic

def lengthBody : Expr := .ite (.isnil (.var 0)) (.lit 0)
  (.bin .add (.call 287 [.snd (.var 0)]) (.lit 1))
def lengthTime (P : Program) : Nat → Nat
  | 0 => 5
  | k+1 => lengthTime P k+P.length+10+scalarCost .add k 1

theorem length_body_execution (P : Program) (h287 : lookup P 287=some lengthBody) (xs : List Value) :
    Eval P [listVal xs] lengthBody (.nat xs.length) (lengthTime P xs.length) := by
  induction xs with
  | nil =>
    have hn : Eval P [listVal ([] : List Value)] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    have hall := Eval.ite_pos (no := .bin .add (.call 287 [.snd (.var 0)]) (.lit 1))
      (by decide : (1:Nat)≠0) hn (Eval.lit (p := P) _ 0)
    simpa [lengthBody,lengthTime,Nat.size_one] using hall
  | cons x xs ih =>
    have hn : Eval P [listVal (x::xs)] (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have args : Evals P [listVal (x::xs)] [.snd (.var 0)] [listVal xs] 4 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)
    have rec := Eval.call args h287 ih
    have add := Eval.bin BinOp.add rec (Eval.lit (p := P) [listVal (x::xs)] 1)
    have hall := Eval.ite_zero (yes := .lit 0) hn add
    convert hall using 1 <;> simp [lengthBody,lengthTime,evalOp,Nat.size_one] <;> ring

def lengthFactor (P : Program) (k : Nat) := P.length+20+scalarCeiling k

theorem lengthTime_bound (P : Program) (k : Nat) : lengthTime P k≤lengthFactor P k*(k+1) := by
  induction k with
  | zero => simp [lengthTime,lengthFactor]; omega
  | succ k ih =>
    have hs : scalarCost .add k 1≤scalarCeiling (k+1) := by
      apply scalarCost_bound BinOp.add k 1 (k+3) <;> (try simp only [evalOp]) <;> omega
    have hm : lengthFactor P k≤lengthFactor P (k+1) := by
      unfold lengthFactor
      have h := scalarCeiling_mono k (k+1) (by omega)
      omega
    have ih' := ih.trans (Nat.mul_le_mul_right (k+1) hm)
    rw [lengthTime]
    unfold lengthFactor at *
    nlinarith

def sampleUnionBody : Expr :=
  .letE (.call 280 [.var 0,.var 0,.var 2,.fst (.var 3),.var 4])
    (.letE (.call 280 [.var 1,.var 2,.var 3,.snd (.var 4),.var 6])
      (.call 276 [.var 1,.var 0,.var 8]))

def sampleUnionFactor (P : Program) (n labels p left right : Nat) :=
  sampleFactor P n labels p left+sampleFactor P n labels p right+unionFactor P n+3*P.length+70

structure SampleCode (P : Program) : Prop where
  h100 : lookup P 100=some appendBody
  h101 : lookup P 101=some rangeBody
  h273 : lookup P 273=some memberBody
  h274 : lookup P 274=some unionScanBody
  h275 : lookup P 275=some unionMemberBody
  h276 : lookup P 276=some physicalUnionBody
  h277 : lookup P 277=some idxBody
  h278 : lookup P 278=some sampleScanBody
  h279 : lookup P 279=some affineTestBody
  h280 : lookup P 280=some sampleBody
  h281 : lookup P 281=some pairBody
  h282 : lookup P 282=some productRowBody
  h283 : lookup P 283=some productRowAdapterBody
  h284 : lookup P 284=some productBody
  h285 : lookup P 285=some seedsBody
  h286 : lookup P 286=some doubleSeedsBody
  h287 : lookup P 287=some lengthBody
  h288 : lookup P 288=some sampleUnionBody

theorem sample_union_body_execution (P : Program) (code : SampleCode P)
    {n : Nat} (labels anchors : List (Fin n)) (p : Nat) (hp : 0<p)
    (seed : Sampling.Seed p × Sampling.Seed p) (left right : Nat) :
    BoundedRun P [vertexListVal labels,vertexListVal anchors,.nat p,doubleSeedVal seed,.nat left,.nat right,.nat n]
      sampleUnionBody (vertexListVal (Sampling.sampleUnionPreparedC labels anchors p hp seed left right).1)
      (sampleUnionFactor P n labels.length p left right*(Sampling.sampleUnionPreparedC labels anchors p hp seed left right).2) := by
  obtain ⟨tl,hl,hL⟩ := sample_body_execution P code.h277 code.h278 code.h279 labels labels p hp seed.1 left
  obtain ⟨tr,hr,hR⟩ := sample_body_execution P code.h277 code.h278 code.h279 labels anchors p hp seed.2 right
  let l := (Sampling.sampleC labels labels p hp seed.1 left).1
  let r := (Sampling.sampleC labels anchors p hp seed.2 right).1
  obtain ⟨tu,hu,hU⟩ := physical_union_body_execution P code.h100 code.h101 code.h273 code.h274 code.h275 l r
  let env0 := [vertexListVal labels,vertexListVal anchors,Value.nat p,doubleSeedVal seed,Value.nat left,Value.nat right,Value.nat n]
  let env1 := vertexListVal l::env0
  let env2 := vertexListVal r::env1
  have argsL : Evals P env0 [.var 0,.var 0,.var 2,.fst (.var 3),.var 4]
      [vertexListVal labels,vertexListVal labels,.nat p,seedVal seed.1,.nat left] 21 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.fst (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
  have runL := Eval.call argsL code.h280 hl
  have argsR : Evals P env1 [.var 1,.var 2,.var 3,.snd (.var 4),.var 6]
      [vertexListVal labels,vertexListVal anchors,.nat p,seedVal seed.2,.nat right] 28 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl)
      (Evals.cons (Eval.snd (Eval.var rfl)) (Evals.cons (Eval.var rfl) (Evals.nil _)))))
  have runR := Eval.call argsR code.h280 hr
  have argsU : Evals P env2 [.var 1,.var 0,.var 8] [vertexListVal l,vertexListVal r,.nat n] 16 :=
    Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.cons (Eval.var rfl) (Evals.nil _)))
  have runU := Eval.call argsU code.h276 hu
  have hall := Eval.letE runL (Eval.letE runR runU)
  refine ⟨21+tl+P.length+1+(28+tr+P.length+1+(16+tu+P.length+1)+1)+1,?_,?_⟩
  · simpa only [sampleUnionBody,Sampling.sampleUnionPreparedC,env0,env1,env2,l,r,seedVal] using hall
  · have hLF : sampleFactor P n labels.length p left≤sampleUnionFactor P n labels.length p left right := by unfold sampleUnionFactor; omega
    have hRF : sampleFactor P n labels.length p right≤sampleUnionFactor P n labels.length p left right := by unfold sampleUnionFactor; omega
    have hUF : unionFactor P n≤sampleUnionFactor P n labels.length p left right := by unfold sampleUnionFactor; omega
    have hL' := hL.trans (Nat.mul_le_mul_right (Sampling.sampleC labels labels p hp seed.1 left).2 hLF)
    have hR' := hR.trans (Nat.mul_le_mul_right (Sampling.sampleC labels anchors p hp seed.2 right).2 hRF)
    have hU' := hU.trans (Nat.mul_le_mul_right (Sampling.physicalUnionC l r).2 hUF)
    have hOver : 3*P.length+70≤3*sampleUnionFactor P n labels.length p left right := by unfold sampleUnionFactor; omega
    simp only [Sampling.sampleUnionPreparedC]
    nlinarith

theorem sampleUnionFactor_mono_labels (P : Program) (n a b p left right : Nat) (h : a≤b) :
    sampleUnionFactor P n a p left right≤sampleUnionFactor P n b p left right := by
  unfold sampleUnionFactor sampleFactor affineFactor idxFactor loopFactor scalarCeiling
  gcongr

end SmallDiameterColoring.SIM14.Family15
