import SmallDiameterColoring.C65Solver18
import SmallDiameterColoring.C65OrdinaryLiftCorrect20

namespace SmallDiameterColoring.D3C65.OrdinaryControl20
open Exec D3 SIM14 SIM14.Propagation Solver18 Preliminary18 FiniteQuotient18
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-- The two concrete frame forms produced by the original ordinary dispatcher.
No arbitrary function occurs in the operational representation. -/
inductive NativeBranch20 : Problem18 → Type
  | same (p : Problem18) (s : State p.vertices) : NativeBranch20 p
  | merge {k : Nat} (G : EGraph (k+1)) (s : State (k+1)) (v z : Fin (k+1))
      (hne : v≠z) : NativeBranch20 ⟨k+1,G,s⟩

def NativeBranch20.child : {p : Problem18} → NativeBranch20 p → Problem18
  | _,.same p s =>⟨p.vertices,p.graph,s⟩
  | _,.merge G s v z hne =>
    ⟨_,quotientGraph18 G v z hne,saturate (quotientGraph18 G v z hne) (quotientState18 s v z hne)⟩

def NativeBranch20.toBranch : {p : Problem18} → NativeBranch20 p → Branch18 p
  | _,.same p s =>sameBranch18 p s
  | _,.merge G s v z hne =>
    ⟨⟨_,quotientGraph18 G v z hne,saturate (quotientGraph18 G v z hne) (quotientState18 s v z hne)⟩,
      fun f u=>f (owner18 v z hne u)⟩

theorem native_child_source20 {p : Problem18} (b : NativeBranch20 p) : b.toBranch.child=b.child := by
  cases b <;> rfl

def problemVal20 (p : Problem18) : Value :=listVal [.nat p.vertices,edgesVal p.graph,stateVal p.state]

def NativeBranch20.frameVal : {p : Problem18} → NativeBranch20 p → Value
  | _,.same _ _ =>listVal [.nat 0]
  | _,.merge (k:=k) _ _ v z _ =>listVal [.nat 1,.nat v.val,.nat z.val,.nat (k+1)]

def NativeBranch20.value {p : Problem18} (b : NativeBranch20 p) : Value :=
  .pair (problemVal20 b.child) b.frameVal

def nativeEquality20 : (p : Problem18) → Fin p.vertices → Fin p.vertices → Option (NativeBranch20 p)
  | ⟨0,_,_⟩,v,_ =>nomatch v
  | ⟨k+1,G,s⟩,v,z =>
    if hne:v≠z then
      if ¬G.graph.Adj v z then some (.merge G s v z hne) else none
    else none

theorem native_equality_source20 (p : Problem18) (v z : Fin p.vertices) :
    (nativeEquality20 p v z).map NativeBranch20.toBranch=equalityTrial18 p v z := by
  rcases p with ⟨n,G,s⟩
  cases n with
  | zero =>exact Fin.elim0 v
  | succ k =>
    unfold nativeEquality20 equalityTrial18
    dsimp only
    split <;> rename_i hne
    · split <;> rfl
    · rfl

def nativePreliminary20 (p : Problem18) (r : Choice18 p.vertices) : List (NativeBranch20 p) :=
  (straightChildren18 p.graph p.state r).map (.same p)++
    (match r with
    | .b4 v z =>(nativeEquality20 p v z).toList.filter (fun b=> !reject b.child.state)
    | _ =>[])

theorem native_preliminary_source20 (p : Problem18) (r : Choice18 p.vertices) :
    (nativePreliminary20 p r).map NativeBranch20.toBranch=preliminaryBranches18 p r := by
  unfold nativePreliminary20 preliminaryBranches18
  rw [List.map_append,List.map_map]
  dsimp only
  cases r with
  | b1 v =>rfl
  | b2 v =>rfl
  | b3 v =>rfl
  | b4 v z =>
    dsimp only
    have source:=native_equality_source20 p v z
    cases found:nativeEquality20 p v z with
    | none =>simp only [found,Option.map] at source;rw [←source];rfl
    | some b =>
      simp only [found,Option.map] at source
      rw [←source]
      simp only [Option.toList_some,List.filter_cons,List.filter_nil,List.map_append,List.map_cons,List.map_nil,
        native_child_source20]
      rw [native_child_source20]
      split <;> rfl

def nativeExpansion20 (p : Problem18) : Option (List (NativeBranch20 p)) :=
  if Parameters18.largeCheck18 p.measure then
    match select18 p.graph p.state with
    | some r =>some (nativePreliminary20 p r)
    | none =>(Controller18.ordinaryForest18 p.graph p.state).map
      (fun trees=>(trees.flatMap Controller18.PhaseTree18.exits).map (.same p))
  else none

theorem native_expansion_source20 (p : Problem18) :
    (nativeExpansion20 p).map (List.map NativeBranch20.toBranch)=expansion18 p := by
  unfold nativeExpansion20 expansion18
  split
  · cases select18 p.graph p.state with
    | some r =>simp only [Option.map,native_preliminary_source20]
    | none =>
      cases Controller18.ordinaryForest18 p.graph p.state with
      | none =>rfl
      | some trees =>simp only [Option.map,List.map_map,Function.comp_def,NativeBranch20.toBranch]
  · rfl

/-- Physical merge frames implement exactly the source owner's lift. -/
theorem native_merge_words20 {k : Nat} (G : EGraph (k+1)) (s : State (k+1))
    (v z : Fin (k+1)) (hne:v≠z) (f : Coloring k) :
    Reconstruction20.liftedWords20 v z (Reconstruction20.coloringWords20 f)=
      Reconstruction20.coloringWords20 ((NativeBranch20.toBranch (.merge G s v z hne)).lift f) :=
  Reconstruction20.lifted_words_source20 v z hne f

end SmallDiameterColoring.D3C65.OrdinaryControl20
