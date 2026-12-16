import SmallDiameterColoring.HeapDataErasure14
import SmallDiameterColoring.MemoryEncoding14
import SmallDiameterColoring.HeapCodeInvariant14

set_option maxHeartbeats 1200000

namespace SmallDiameterColoring.SIM14.HeapControl14

open CommonMemory14

-- An absolute constant; neither the degree nor this coefficient depends on
-- the runtime input, recursion depth, or an externally supplied source solver.
def machineCoefficient14 : Nat := 129*6145^5

theorem eval_pointer_execution {p : Program} {env : List Value} {entry : Expr} {v : Value} {t : Nat}
    (ev : Eval p env entry v t) (h : Heap) (root : Nat) (hr : EnvRoot h env root) :
    ∃ h' out charge,
      Runs p (Code.codeWidth p entry) charge ⟨h,.eval root entry,[]⟩ ⟨h',.ret out,[]⟩ ∧
      DataRuns p ⟨h,.eval root entry,[]⟩ ⟨h',.ret out,[]⟩ ∧
      dataStep p ⟨h',.ret out,[]⟩=none ∧
      Represents h' out v ∧
      (∀ q w, Represents h q w → Represents h' q w) ∧
      h'.length≤h.length+t ∧ out.size≤(h.length+t).size ∧
      (heapWord h').length≤6*((bits h+t)*(2*(bits h+t)+3)+1) ∧
      charge≤machineCoefficient14*(bits h+t+Code.codeWidth p entry+20)^30 := by
  let cw := Code.codeWidth p entry
  let K := bits h+t+cw+20
  have hK : 1≤K := by dsimp [K]; omega
  obtain ⟨h',out,heapTicks,he,hout,live,hlen,haddr,hbits,hcost⟩ := eval_heap_polynomial ev h root hr
  obtain ⟨raw,rawRun,rawBound⟩ := heap_eval_runs he []
  have hroot := hr.address_bound
  have hlen0 := length_le_bits h
  have hrsize := pointer_size_le_self root
  have hw : WidthBound (bits h) ⟨h,.eval root entry,[]⟩ := by
    constructor
    · change root.size≤bits h
      omega
    · simp
  obtain ⟨charge,run,hcharge⟩ := lift_raw_polynomial (cw := cw) rawRun (bits h) hw
  have hbase : bits h+t+3≤K := by dsimp [K]; omega
  have hp := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left hbase 6)
  have hheap : heapTicks≤1024*K^6 := hcost.trans hp
  have hk6 : K≤K^6 := Nat.le_pow (by decide)
  have hsmall : bits h+cw+19≤K := by dsimp [K]; omega
  have harg : bits h+2*raw+cw+19≤6145*K^6 := by omega
  have hpower := Nat.mul_le_mul_left 129 (Nat.pow_le_pow_left harg 5)
  have algebra (x : Nat) : 129*(6145*x^6)^5=machineCoefficient14*x^30 := by
    unfold machineCoefficient14
    ring
  have heq := algebra K
  rw [heq] at hpower
  have hword := heapWord_length h'
  have hwordbound := Nat.mul_le_mul_left 6 hbits
  refine ⟨h',out,charge,run,erase_run run,rfl,hout,live,hlen,haddr,hword.trans hwordbound,?_⟩
  have hb : charge≤129*(bits h+2*raw+cw+19)^5 := by
    simpa only [List.length_nil,Nat.add_zero] using hcharge
  exact hb.trans hpower

-- Every control value in any priced execution prefix belongs to an explicit
-- finite code pool; the code-width parameter is therefore derived, not assumed.
theorem pointer_execution_static_code {p : Program} {entry : Expr} {h : Heap} {root : Nat}
    {middle : Config} {charge : Nat}
    (pre : Runs p (Code.codeWidth p entry) charge ⟨h,.eval root entry,[]⟩ middle) :
    CodeInvariant14.Valid p entry middle := CodeInvariant14.reachable_code_valid pre

end SmallDiameterColoring.SIM14.HeapControl14
