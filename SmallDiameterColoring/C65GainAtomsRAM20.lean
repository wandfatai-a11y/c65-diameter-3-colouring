import SmallDiameterColoring.C65GainDomainFees20

namespace SmallDiameterColoring.D3C65.Gain.Physical20
open Exec SIM14 SIM14.Propagation Physical19
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def atomsRows20 {n : Nat} (vs : List (Fin n)) : State n :=
  vs.flatMap (fun v => [(v,0),(v,1),(v,2)])

theorem atoms_rows_source20 (n : Nat) : atomsRows20 (List.finRange n)=Exec.atoms n := by
  have colors : List.finRange 3=[0,1,2] := by decide
  simp only [atomsRows20,Exec.atoms,List.product,colors,List.map_cons,List.map_nil]

def atomHead20 (color : Nat) : Expr := .pair (.fst (.var 1)) (.lit color)
def atomsEmitBody20 : Expr := .ite (.isnil (.var 0)) .nil
  (.letE (.call 9636 [.snd (.var 0)])
    (.pair (atomHead20 0) (.pair (atomHead20 1) (.pair (atomHead20 2) (.var 0)))))
def atomsTime20 (code : Program) (k : Nat) : Nat := 5+k*(code.length+31)

theorem atoms_emit_execution20 {n : Nat} (code : Program) (self : lookup code 9636=some atomsEmitBody20)
    (vs : List (Fin n)) :
    Eval code [natsVal (vs.map Fin.val)] atomsEmitBody20 (stateVal (atomsRows20 vs)) (atomsTime20 code vs.length) := by
  induction vs with
  | nil =>
    have test : Eval code [natsVal ([] : List Nat)] (.isnil (.var 0)) (.nat 1) 2 := Eval.isnil_nil (Eval.var rfl)
    simpa only [atomsEmitBody20,atomsRows20,List.flatMap_nil,stateVal,natsVal,List.map_nil,listVal,
      atomsTime20,List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.size_one] using
      Eval.ite_pos (no:=.letE (.call 9636 [.snd (.var 0)])
        (.pair (atomHead20 0) (.pair (atomHead20 1) (.pair (atomHead20 2) (.var 0)))))
        (by decide : (1:Nat)≠0) test (Eval.nil _)
  | cons v vs ih =>
    let env0:=[natsVal ((v::vs).map Fin.val)]
    let env1:=stateVal (atomsRows20 vs)::env0
    have args : Evals code env0 [.snd (.var 0)] [natsVal (vs.map Fin.val)] 4 :=
      Evals.cons (Eval.snd (Eval.var rfl)) (Evals.nil _)
    have call:=Eval.call args self ih
    have zero : Eval code env1 (atomHead20 0) (pairVal (indexPair (v,(0:Color)))) 5 := by
      simpa only [atomHead20,Nat.size_zero] using Eval.pair
        (Eval.fst (Eval.var (p:=code) (env:=env1) (i:=1) rfl)) (Eval.lit env1 0)
    have one : Eval code env1 (atomHead20 1) (pairVal (indexPair (v,(1:Color)))) 6 := by
      simpa only [atomHead20,Nat.size_one] using Eval.pair
        (Eval.fst (Eval.var (p:=code) (env:=env1) (i:=1) rfl)) (Eval.lit env1 1)
    have size2 : (2:Nat).size=2 := by
      change Nat.size (Nat.bit false 1)=2
      rw [Nat.size_bit (by decide),Nat.size_one]
    have two : Eval code env1 (atomHead20 2) (pairVal (indexPair (v,(2:Color)))) 7 := by
      simpa only [atomHead20,size2] using Eval.pair
        (Eval.fst (Eval.var (p:=code) (env:=env1) (i:=1) rfl)) (Eval.lit env1 2)
    have build:=Eval.pair zero (Eval.pair one (Eval.pair two (Eval.var (p:=code) (env:=env1) (i:=0) rfl)))
    have test : Eval code env0 (.isnil (.var 0)) (.nat 0) 2 := Eval.isnil_pair (Eval.var rfl)
    have run:=Eval.ite_zero (yes:=.nil) test (Eval.letE call build)
    convert run using 1 <;>
      simp only [atomsEmitBody20,atomsRows20,List.flatMap_cons,stateVal,List.map_append,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,listVal,atomsTime20,List.length_cons] <;> ring

def atomsBody20 : Expr := .letE (.call 101 [.var 0]) (.call 9636 [.var 0])
def atomsExtra20 : Program := [(9636,atomsEmitBody20),(9637,atomsBody20)]
def atomsProgram20 : Program := quotientDomainProgram20++atomsExtra20

theorem atoms_execution20 (n : Nat) :
    Eval atomsProgram20 [.nat n] atomsBody20 (stateVal (Exec.atoms n))
      (Arithmetic.rangeTime atomsProgram20 n+atomsTime20 atomsProgram20 n+2*atomsProgram20.length+9) := by
  let code:=atomsProgram20
  let env0:=[Value.nat n]
  let env1:=natsVal (List.range n)::env0
  have range:=Arithmetic.range_body_execution code (show lookup code 100=some Arithmetic.appendBody from rfl)
    (show lookup code 101=some Arithmetic.rangeBody from rfl) n
  have args0 : Evals code env0 [.var 0] [.nat n] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have first:=Eval.call args0 (show lookup code 101=some Arithmetic.rangeBody from rfl) range
  have emit:=atoms_emit_execution20 code (show lookup code 9636=some atomsEmitBody20 from rfl) (List.finRange n)
  rw [List.map_coe_finRange,atoms_rows_source20,List.length_finRange] at emit
  have args1 : Evals code env1 [.var 0] [natsVal (List.range n)] 3 := Evals.cons (Eval.var rfl) (Evals.nil _)
  have last:=Eval.call args1 (show lookup code 9636=some atomsEmitBody20 from rfl) emit
  convert Eval.letE first last using 1 <;> try simp only [atomsBody20,code] <;> ring

end SmallDiameterColoring.D3C65.Gain.Physical20
