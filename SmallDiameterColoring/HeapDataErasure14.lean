import SmallDiameterColoring.HeapControlResource14

set_option maxHeartbeats 1200000

namespace SmallDiameterColoring.SIM14.HeapControl14

open CommonMemory14

-- Data-only routines contain no bit-size calculation, tariff, or accumulated
-- observer. Their exact projection correspondence is proved below.
def readAtData : Heap → Nat → Option Cell
  | [],_ => none
  | cell::_,0 => some cell
  | _::tail,k+1 => readAtData tail k

def readData (h : Heap) : Nat → Option Cell
  | 0 => none
  | p+1 => readAtData h p

def allocateData : Heap → Cell → Heap × Nat
  | [],c => ([c],1)
  | head::tail,c => let a := allocateData tail c; (head::a.1,a.2+1)

def readListData (h : Heap) : Nat → Nat → Option Nat
  | p,0 => match readData h p with
    | some (.pair a _) => some a
    | _ => none
  | p,k+1 => match readData h p with
    | some (.pair _ tail) => readListData h tail k
    | _ => none

theorem readAtData_exact (h : Heap) (k : Nat) : readAtData h k=(readAt h k).1 := by
  induction h generalizing k with
  | nil => rfl
  | cons c tail ih => cases k with
    | zero => rfl
    | succ k => exact ih k

theorem readData_exact (h : Heap) (p : Nat) : readData h p=(CommonMemory14.read h p).1 := by
  cases p with
  | zero => rfl
  | succ p => exact readAtData_exact h p

theorem allocateData_exact (h : Heap) (c : Cell) :
    allocateData h c=((allocate h c).memory,(allocate h c).address) := by
  induction h with
  | nil => rfl
  | cons head tail ih => simp only [allocateData,allocate,ih]

theorem readListData_exact (h : Heap) (p i : Nat) : readListData h p i=(readList h p i).1 := by
  induction i generalizing p with
  | zero => simp only [readListData,readList,readData_exact]; rfl
  | succ i ih =>
    simp only [readListData,readList,readData_exact]
    split <;> simp_all only

-- This is the executed transition. Only heap data and finite program syntax
-- decide the next configuration. The cost observer is a separate annotation.
def dataStep (p : Program) (cfg : Config) : Option Config :=
  let h := cfg.heap
  let k := cfg.stack
  match cfg.mode with
  | .eval env e => match e with
    | .var i => (readListData h env i).map (fun ptr => ⟨h,.ret ptr,k⟩)
    | .lit n => let a := allocateData h (.atom n); some ⟨a.1,.ret a.2,k⟩
    | .nil => some ⟨h,.ret 0,k⟩
    | .pair a b => some ⟨h,.eval env a,.pairLeft b env::k⟩
    | .fst e => some ⟨h,.eval env e,.fst::k⟩
    | .snd e => some ⟨h,.eval env e,.snd::k⟩
    | .isnil e => some ⟨h,.eval env e,.isnil::k⟩
    | .bin op a b => some ⟨h,.eval env a,.binLeft op b env::k⟩
    | .ite c yes no => some ⟨h,.eval env c,.ite yes no env::k⟩
    | .letE e body => some ⟨h,.eval env e,.letE body env::k⟩
    | .call label es => some ⟨h,.args env es,.call label::k⟩
  | .args _ [] => some ⟨h,.retArgs 0,k⟩
  | .args env (e::es) => some ⟨h,.eval env e,.argsHead es env::k⟩
  | .retArgs args => match k with
    | .argsTail head::rest => let a := allocateData h (.pair head args); some ⟨a.1,.retArgs a.2,rest⟩
    | .call label::rest => (lookup p label).map (fun body => ⟨h,.eval args body,rest⟩)
    | _ => none
  | .ret ptr => match k with
    | [] => none
    | .pairLeft right env::rest => some ⟨h,.eval env right,.pairRight ptr::rest⟩
    | .pairRight head::rest => let a := allocateData h (.pair head ptr); some ⟨a.1,.ret a.2,rest⟩
    | .fst::rest => match readData h ptr with
      | some (.pair a _) => some ⟨h,.ret a,rest⟩
      | _ => none
    | .snd::rest => match readData h ptr with
      | some (.pair _ b) => some ⟨h,.ret b,rest⟩
      | _ => none
    | .isnil::rest =>
      let a := allocateData h (.atom (if ptr=0 then 1 else 0))
      some ⟨a.1,.ret a.2,rest⟩
    | .binLeft op right env::rest => some ⟨h,.eval env right,.binRight op ptr::rest⟩
    | .binRight op first::rest => match readData h first,readData h ptr with
      | some (.atom a),some (.atom b) =>
        let r := allocateData h (.atom (evalOp op a b)); some ⟨r.1,.ret r.2,rest⟩
      | _,_ => none
    | .ite yes no env::rest => match readData h ptr with
      | some (.atom n) => some ⟨h,.eval env (if n=0 then no else yes),rest⟩
      | _ => none
    | .letE body env::rest => let a := allocateData h (.pair ptr env); some ⟨a.1,.eval a.2 body,rest⟩
    | .argsHead es env::rest => some ⟨h,.args env es,.argsTail ptr::rest⟩
    | _ => none

theorem dataStep_exact (p : Program) (cfg : Config) :
    (rawStep p cfg).map Prod.fst=dataStep p cfg := by
  rcases cfg with ⟨h,m,k⟩
  cases m with
  | eval env e =>
    cases e <;> simp only [rawStep,dataStep,readListData_exact,allocateData_exact,
      Option.map_map,Function.comp_def,Option.map]
    all_goals first | rfl | (rename_i i; cases he : (readList h env i).1 <;> simp_all)
  | args env es => cases es <;> rfl
  | retArgs args =>
    cases k with
    | nil => rfl
    | cons f rest => cases f <;> simp [rawStep,dataStep,allocateData_exact,
        Option.map_map,Function.comp_def]
  | ret ptr =>
    cases k with
    | nil => rfl
    | cons f rest =>
      cases f <;> simp only [rawStep,dataStep,readData_exact,allocateData_exact,
        Option.map_map,Function.comp_def,Option.map]
      all_goals repeat' first | rfl | (simp_all [Option.map]) | (split at *)
      all_goals subst_vars
      all_goals rfl

theorem step_erases_observer (p : Program) (cw : Nat) (cfg : Config) :
    (step p cw cfg).map Prod.fst=dataStep p cfg := by
  rw [←dataStep_exact]
  simp [step,Option.map_map,Function.comp_def]

inductive DataRuns (p : Program) : Config → Config → Prop where
  | refl (a) : DataRuns p a a
  | next {a b final} (hs : dataStep p a=some b) (tail : DataRuns p b final) : DataRuns p a final

theorem erase_run {p : Program} {cw charge : Nat} {a b : Config} (hr : Runs p cw charge a b) :
    DataRuns p a b := by
  induction hr with
  | refl => exact .refl _
  | next hs ht ih =>
    have he := congrArg (Option.map Prod.fst) hs
    rw [step_erases_observer] at he
    exact .next (by simpa only [Option.map] using he) ih

end SmallDiameterColoring.SIM14.HeapControl14
