import SmallDiameterColoring.C65SamplingForest19
import SmallDiameterColoring.C65SamplingPolynomial19

namespace SmallDiameterColoring.D3C65.SamplingCost19
open Exec D3 SIM14
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def nodePolynomialConstant19 : Nat := 10000000000000000000000000000000000000000*(Propagation.rulesProgram15.length+100)

theorem grow_node_uniform19 (M : Nat) (hM : 1≤M) :
    growNodeBudget19 M M M M M M≤nodePolynomialConstant19*M^16 := by
  have h0 : M^0≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h1 : M^1≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h2 : M^2≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h3 : M^3≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h4 : M^4≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h5 : M^5≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h6 : M^6≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h7 : M^7≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h8 : M^8≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h9 : M^9≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h10 : M^10≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h11 : M^11≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h12 : M^12≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h13 : M^13≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h14 : M^14≤M^16 := Nat.pow_le_pow_right hM (by decide)
  have h15 : M^15≤M^16 := Nat.pow_le_pow_right hM (by decide)
  simp only [nodePolynomialConstant19,growNodeBudget19,rejectBudget19,exitBudget19,lostBudget19,measureBudget19,selectRowsBudget19,liveBudget19,pivotRowsBudget19,sourceRowsBudget19,targetsBudget19,targetTestBudget19,chooseColorBudget19,servesCountBudget19,ternariesBudget19,ternaryBudget19,pairFee19,indexBits19,bitTariff19,rangeBudget19,Arithmetic.scalarCeiling,childrenBudget19,Ordinary19.servesBudget19,Ordinary19.servesTwoBudget19,Ordinary19.hit3Budget19,Ordinary19.binaryPath2Budget19,Ordinary19.binary3PathBudget19,Ordinary19.favorableBudget19,Ordinary19.exactTwoBudget19,Ordinary19.queryFee19,Propagation.memFactor,Propagation.eqBudget]
  generalize Propagation.rulesProgram15.length=P
  have p0 := Nat.mul_le_mul_left P h0
  have p1 := Nat.mul_le_mul_left P h1
  have p2 := Nat.mul_le_mul_left P h2
  have p3 := Nat.mul_le_mul_left P h3
  have p4 := Nat.mul_le_mul_left P h4
  have p5 := Nat.mul_le_mul_left P h5
  have p6 := Nat.mul_le_mul_left P h6
  have p7 := Nat.mul_le_mul_left P h7
  have p8 := Nat.mul_le_mul_left P h8
  have p9 := Nat.mul_le_mul_left P h9
  have p10 := Nat.mul_le_mul_left P h10
  have p11 := Nat.mul_le_mul_left P h11
  have p12 := Nat.mul_le_mul_left P h12
  have p13 := Nat.mul_le_mul_left P h13
  have p14 := Nat.mul_le_mul_left P h14
  have p15 := Nat.mul_le_mul_left P h15
  simp only [Nat.pow_zero,Nat.pow_one] at *
  ring_nf at *
  omega

def physicalScale19 (N : Nat) : Nat := (N+100)^2

theorem scale_bounds19 (N : Nat) : 1≤physicalScale19 N ∧ N≤physicalScale19 N ∧ 3*N≤physicalScale19 N ∧ N*N≤physicalScale19 N ∧ (N+2)*(N+1)≤physicalScale19 N := by
  unfold physicalScale19
  constructor
  · exact Nat.one_le_pow _ _ (by omega)
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem grow_node_physical_polynomial19 (n N L e k B : Nat) (hn:n≤N) (hl:L≤3*N)
    (he:e≤N*N) (hk:k≤N*N) (hb:B≤(N+2)*(N+1)) :
    growNodeBudget19 n N L e k B≤nodePolynomialConstant19*(N+100)^32 := by
  let M:=physicalScale19 N
  have bounds:=scale_bounds19 N
  have nM:n≤M := hn.trans bounds.2.1
  have lM:L≤M := hl.trans bounds.2.2.1
  have eM:e≤M := he.trans bounds.2.2.2.1
  have kM:k≤M := hk.trans bounds.2.2.2.1
  have bM:B≤M := hb.trans bounds.2.2.2.2
  have mono:growNodeBudget19 n N L e k B≤growNodeBudget19 M M M M M M := by
    simp only [growNodeBudget19,rejectBudget19,exitBudget19,lostBudget19,measureBudget19,selectRowsBudget19,liveBudget19,pivotRowsBudget19,sourceRowsBudget19,targetsBudget19,targetTestBudget19,chooseColorBudget19,servesCountBudget19,ternariesBudget19,ternaryBudget19,pairFee19,indexBits19,bitTariff19,rangeBudget19,Arithmetic.scalarCeiling,childrenBudget19,Ordinary19.servesBudget19,Ordinary19.servesTwoBudget19,Ordinary19.hit3Budget19,Ordinary19.binaryPath2Budget19,Ordinary19.binary3PathBudget19,Ordinary19.favorableBudget19,Ordinary19.exactTwoBudget19,Ordinary19.queryFee19,Propagation.memFactor,Propagation.eqBudget]
    gcongr <;> omega
  have bound:=mono.trans (grow_node_uniform19 M bounds.1)
  simpa only [M,physicalScale19,←Nat.pow_mul] using bound

theorem preparation_extra_uniform19 (M : Nat) (hM:1≤M) :
    familyBudget19 M M M M M+sampleBudget19 M M M M+measureBudget19 M M+(3+bitTariff19 (M+3))≤
      100000000000000000000*M^24 := by
  have h0 : M^0≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h1 : M^1≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h2 : M^2≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h3 : M^3≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h4 : M^4≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h5 : M^5≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h6 : M^6≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h7 : M^7≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h8 : M^8≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h9 : M^9≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h10 : M^10≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h11 : M^11≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h12 : M^12≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h13 : M^13≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h14 : M^14≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h15 : M^15≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h16 : M^16≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h17 : M^17≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h18 : M^18≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h19 : M^19≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h20 : M^20≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h21 : M^21≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h22 : M^22≤M^24 := Nat.pow_le_pow_right hM (by decide)
  have h23 : M^23≤M^24 := Nat.pow_le_pow_right hM (by decide)
  simp only [familyBudget19,sampleBudget19,markedRowsBudget19,markedBudget19,labelBudget19,labelMagnitude19,indexBudget19,ternariesBudget19,measureBudget19,cutoffRowBudget19,cutoffBits19,massBits19,endpointBudget19,preparationBudget19,pathsBudget19,canonicalBudget19,testBudget19,exactBudget19,radiusBudget19,orientedBudget19,rawBudget19,degreeBudget19,interiorBudget19,ternaryBudget19,edgeBudget19,pairsBudget19,rangeBudget19,pairFee19,indexBits19,bitTariff19,factorialBudget19,arithmeticBits19,Arithmetic.scalarCeiling]
  simp only [Nat.pow_zero,Nat.pow_one] at *
  ring_nf at *
  omega

def initialBudget19 (n L e p j : Nat) : Nat := chooseSeedBudget19 n L e p j+familyBudget19 n L e p j+
  sampleBudget19 n L p j+measureBudget19 n L+(3+bitTariff19 (n+3))

def preludeConstant19 : Nat := 100000000000000000000+1000000000000000

theorem initial_uniform19 (M : Nat) (hM:1≤M) : initialBudget19 M M M M M≤preludeConstant19*M^24 := by
  have choose:=choose_seed_uniform_polynomial19 M hM
  have extra:=preparation_extra_uniform19 M hM
  unfold initialBudget19 preludeConstant19
  nlinarith

theorem initial_physical_polynomial19 (n N L e p j : Nat) (hn:n≤N) (hl:L≤3*N)
    (he:e≤N*N) (hp:p≤2*N) (hj:j≤2*N) : initialBudget19 n L e p j≤preludeConstant19*(N+100)^48 := by
  let M:=physicalScale19 N
  have bounds:=scale_bounds19 N
  have nM:n≤M := hn.trans bounds.2.1
  have lM:L≤M := hl.trans bounds.2.2.1
  have eM:e≤M := he.trans bounds.2.2.2.1
  have pM:p≤M := hp.trans (by have:=bounds.2.2.1; omega)
  have jM:j≤M := hj.trans (by have:=bounds.2.2.1; omega)
  have mono:initialBudget19 n L e p j≤ initialBudget19 M M M M M := by
    simp only [initialBudget19,chooseSeedBudget19,scoreBudget19,seedsBudget19,familyBudget19,sampleBudget19,markedRowsBudget19,markedBudget19,labelBudget19,labelMagnitude19,indexBudget19,ternariesBudget19,measureBudget19,cutoffRowBudget19,cutoffBits19,massBits19,endpointBudget19,preparationBudget19,pathsBudget19,canonicalBudget19,testBudget19,exactBudget19,radiusBudget19,orientedBudget19,rawBudget19,degreeBudget19,interiorBudget19,ternaryBudget19,edgeBudget19,pairsBudget19,rangeBudget19,pairFee19,indexBits19,bitTariff19,factorialBudget19,arithmeticBits19,Arithmetic.scalarCeiling]
    gcongr <;> omega
  have bound:=mono.trans (initial_uniform19 M bounds.1)
  simpa only [M,physicalScale19,←Nat.pow_mul] using bound

theorem tree_addresses_positive19 {n : Nat} (tree : Controller18.PhaseTree18 n) : 1≤tree.addresses.length := by
  cases tree <;> simp [Controller18.PhaseTree18.addresses]

theorem forest_roots_le_addresses19 {n : Nat} (trees : List (Controller18.PhaseTree18 n)) :
    trees.length≤forestAddresses19 trees := by
  induction trees with
  | nil => rfl
  | cons t ts ih =>
    have positive:=tree_addresses_positive19 t
    simp only [forestAddresses19,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem generated_guesses_le_addresses19 {n : Nat} (G : EGraph n) (initial : State n)
    (rows : List (SmallDiameterColoring.C65.Geometry17.Route n × Nat)) (seeds : List (Fin n)) (fuel : Nat) :
    3^seeds.length≤forestAddresses19 (forestDataC19 G initial rows seeds fuel).1 := by
  have roots:=forest_roots_le_addresses19 (forestDataC19 G initial rows seeds fuel).1
  have length:(forestDataC19 G initial rows seeds fuel).1.length=3^seeds.length := by
    simp only [forestDataC19,Costed.mapM_value,List.length_map,Sampling.coloringsDataC_length]
  rwa [length] at roots

def compositionConstant19 : Nat := preludeConstant19+nodePolynomialConstant19+Ordinary19.pinChildConstant19+
  (10*D2Program15.d2Program15.length+200)+10

theorem compose_tariffs19 (A B C D Z V initial generation pins nodes : Nat)
    (one:1≤Z) (hi:initial≤A*Z) (hg:generation≤Z*V*D)
    (hp:pins≤V*((C+4)*Z)) (hn:nodes≤B*Z*V) :
    initial+generation+pins+nodes+8≤(A+B+C+D+10)*Z*(V+1) := by
  nlinarith

theorem chosen_budget_polynomial19 (n N L e p j seedsCount rowsCount V : Nat)
    (hn:n≤N) (hl:L≤3*N) (he:e≤N*N) (hp:p≤2*N) (hj:j≤2*N)
    (hc:seedsCount≤N) (hk:rowsCount≤N*N) (hv:3^seedsCount≤V) :
    chosenForestBudget19 n N L e p j seedsCount rowsCount V≤compositionConstant19*(N+100)^48*(V+1) := by
  let Z:=(N+100)^48
  have one : 1≤Z := Nat.one_le_pow _ _ (by omega)
  have initial:=initial_physical_polynomial19 n N L e p j hn hl he hp hj
  have b : (n+2)*(n+1)≤(N+2)*(N+1) := by gcongr
  have node32:=grow_node_physical_polynomial19 n N L e rowsCount ((n+2)*(n+1)) hn hl he hk b
  have node : growNodeBudget19 n N L e rowsCount ((n+2)*(n+1))≤nodePolynomialConstant19*Z :=
    node32.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  have pin : Ordinary19.guessBudget19 N≤Ordinary19.pinChildConstant19*Z := by
    unfold Ordinary19.guessBudget19
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by omega : N+5≤N+100) 10).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have count : seedsCount+1≤Z :=
    (show seedsCount+1≤N+100 by omega).trans (Nat.le_self_pow (by decide) _)
  have generation := Nat.mul_le_mul (Nat.mul_le_mul count hv)
    (Nat.le_refl (10*D2Program15.d2Program15.length+200))
  have pins:=Nat.mul_le_mul hv (show Ordinary19.guessBudget19 N+4≤(Ordinary19.pinChildConstant19+4)*Z by nlinarith)
  have nodes:=Nat.mul_le_mul_right V node
  have form : chosenForestBudget19 n N L e p j seedsCount rowsCount V=
      initialBudget19 n L e p j+(seedsCount+1)*3^seedsCount*(10*D2Program15.d2Program15.length+200)+
      3^seedsCount*(Ordinary19.guessBudget19 N+4)+
      growNodeBudget19 n N L e rowsCount ((n+2)*(n+1))*V+8 := by
    simp only [chosenForestBudget19,forestDataBudget19,initialBudget19]
    omega
  rw [form]
  unfold compositionConstant19
  change _≤(preludeConstant19+nodePolynomialConstant19+Ordinary19.pinChildConstant19+
    (10*D2Program15.d2Program15.length+200)+10)*Z*(V+1)
  change initialBudget19 n L e p j≤preludeConstant19*Z at initial
  exact compose_tariffs19 preludeConstant19 nodePolynomialConstant19 Ordinary19.pinChildConstant19
    (10*D2Program15.d2Program15.length+200) Z V _ _ _ _ one initial generation pins nodes


/-- The bit bound and route count come from the family actually constructed, and
    the number of guesses is paid by the addresses of the actual attempted forest. -/
theorem sampled_forest_polynomial_cost19 {n N p : Nat} (G : EGraph n) (initial : State n)
    (hp : 0<p) (j : Nat) (seed : Sampling.Seed p) (chosen : (chooseSeed19 G initial hp j).1=some seed)
    (hn:n≤N) (hl:initial.length≤3*N) (he:G.edges.length≤N*N) (prime:p≤2*N) (cutoff:j≤2*N) :
    (sampleForestC19 G initial hp j).2≤compositionConstant19*(N+100)^48*
      (forestAddresses19 (forestDataC19 G initial (integerFamily19 G initial hp j seed).1
        (sampleC19 initial hp seed j).1 (mu initial+1)).1+1) := by
  have source:=chosen_forest_cost19 G initial hp j seed chosen hn hl he
  have sample:=(sample_length19 initial hp seed j).trans hn
  have rows:=(integer_family_size19 G initial hp j seed).1.trans
    (Nat.mul_le_mul hn hn)
  have addresses:=generated_guesses_le_addresses19 G initial (integerFamily19 G initial hp j seed).1
    (sampleC19 initial hp seed j).1 (mu initial+1)
  exact source.trans (chosen_budget_polynomial19 n N initial.length G.edges.length p j _ _ _
    hn hl he prime cutoff sample rows addresses)

end SmallDiameterColoring.D3C65.SamplingCost19
