# List 3-Colouring of Graphs of Diameter Three in Time $2^{O(\sqrt{n\log n})}$, Machine-Checked in Lean 4

Wandson Figueira de Ataide

15 December 2026

*Markdown rendering generated from C65_REVISED_20.tex. The LaTeX source is authoritative.*

## Abstract

We give a deterministic algorithm that solves <span class="smallcaps">List 3-Colouring</span> on $n$-vertex simple graphs of diameter at most three in time $\mathrm{poly}(n)\cdot2^{O(\sqrt{N\log N})}$, where $N$ is the number of vertices whose list still contains three colours after unit propagation; since $N\le n$ this is $2^{O(\sqrt{n\log n})}$. The previously published bounds for this class are $2^{O((n\log n)^{2/3})}$ of Dębski, Piecyk and Rzążewski and $2^{O(n^{2/3-\varepsilon})}$, $\varepsilon<1/33$, of Groenland, Koerts and Spirkl. Because the NP-hardness reduction of Mertzios and Spirakis for diameter three is quadratic, the Exponential Time Hypothesis rules out $2^{o(\sqrt n)}$ for this class, so the bound proved here is within a $\sqrt{\log n}$ factor of that barrier.

The argument fixes one oriented length-three route per eligible pair of ternary vertices, weights it by the inverse degree of its first interior vertex, selects a single deterministic affine margin by an exact integer argmax, and trims excessive weighted loads at both endpoints. A route remains useful when its second interior vertex becomes binary: its target migrates rather than disappearing.

The algorithm, its soundness, its completeness, its determinism and its running time are formalised in Lean 4 and checked by the Lean kernel. The development contains no `sorry` and no project-specific axiom: the $6567$ audited theorems of the dependency closure depend only on `propext`, `Classical.choice` and `Quot.sound`. The running-time bound is proved for an explicitly defined tariffed RAM in which every scalar operation is charged according to the bit sizes of its operands and no instruction evaluates an arbitrary function. Each lemma below carries the name of the Lean declaration that discharges it, and the six lemmas whose formalisation is incomplete are marked as such. Appendix [A](#sec:binary-appendix) proves, by conventional mathematics, a deterministic binary multitape simulation of the three certified RAM executions with cubic overhead. Full binary certification in Lean remains pending. This work has not been peer reviewed.

## Introduction

<span class="smallcaps">3-Colouring</span> is NP-complete, and remains so under strong structural restrictions. A fruitful line of work asks for which graph classes the trivial $3^n$ enumeration can be beaten by a *subexponential* factor. Bounded diameter is a natural such restriction, and the picture is sharply split. For diameter at most two, Mertzios and Spirakis \[[5](#bib-MS16)\] gave the first subexponential algorithm, running in time $2^{O(\sqrt{n\log n})}$. For diameter at least four no subexponential algorithm is possible under the Exponential Time Hypothesis (ETH) of Impagliazzo and Paturi \[[4](#bib-IP01)\]: a textbook reduction from NAE-SAT produces graphs of diameter four, and Mertzios and Spirakis \[[5](#bib-MS16)\] showed that under ETH diameter-four instances admit no $2^{o(n)}$ algorithm.

Diameter three is the remaining interesting case, and it is harder than diameter two in a precise sense: the reduction of Mertzios and Spirakis \[[5](#bib-MS16)\] showing NP-hardness for diameter three is quadratic in size, so under ETH no $2^{o(\sqrt n)}$ algorithm exists for this class, as observed by Dębski, Piecyk and Rzążewski \[[1](#bib-DPR21)\] (§1). Between that $\sqrt n$ floor and the trivial bound, the published upper bounds are

<div class="center">

|  |  |  |
|:---|:---|:---|
| Mertzios, Spirakis \[[5](#bib-MS16)\] | $2^{O(\min\{\delta\Delta,\,(n/\delta)\log\delta\})}$ | degree-parameterised |
| Dębski, Piecyk, Rzążewski \[[1](#bib-DPR21)\] | $2^{O((n\log n)^{2/3})}$ |  |
| Groenland, Koerts, Spirkl \[[3](#bib-GKS26)\] | $2^{O(n^{2/3-\varepsilon})}$, $\varepsilon<1/33$ |  |

</div>

All three also hold, or are stated by their authors, for the more general <span class="smallcaps">List 3-Colouring</span> problem, in which each vertex carries a list of permitted colours.

### Our result

<div id="thm:main" class="theorem">

**Theorem 1**. *There is a deterministic algorithm that, given a finite simple graph $G$ on $n$ labelled vertices of diameter at most three together with lists $L_x\subseteq\{0,1,2\}$, decides whether a valid list colouring exists and outputs one when it does, in time

$$
\mathrm{poly}(n)\cdot2^{O\left(\sqrt{N\log_2(N+2)}\right)},
$$

where $N$ is the number of vertices whose list still has three elements after unit propagation, on the canonical explicit representation of Section [2](#sec:prelim).*

</div>

<div id="cor:n" class="corollary">

**Corollary 2**. *Since $N\le n$ and $\mathrm{poly}(n)=2^{O(\log n)}$, the same algorithm runs in time $2^{O(\sqrt{n\log n})}$.*

</div>

Corollary [2](#cor:n) is the bound to compare with the table above; it improves the exponent from $n^{2/3-\varepsilon}$ to $\sqrt{n\log n}$, and is within a factor $\sqrt{\log n}$ in the exponent of the ETH barrier. The parameterised form of Theorem [1](#thm:main) is stronger, and is what the proof actually establishes: instances that unit propagation largely resolves are handled in time governed by what survives propagation rather than by $n$.

Two remarks on the comparison. First, the measure $N$ is taken *after* the initial closure, which is where the gain over a naive measure lies; Section [2](#sec:prelim) fixes this precisely, since a measure taken before closure would make the statement weaker and a measure taken after an unspecified amount of preprocessing would make it vacuous. Second, we claim no originality beyond what a finite literature search can establish; see Section [14](#sec:limits).

### Our contribution, and its antecedents

Branching frameworks for colouring and the reduction of a ternary-free state to a binary terminal both have established antecedents, and we claim neither. Correspondence colouring and local palette transport likewise have antecedents, including Dvořák and Postle \[[2](#bib-DP18)\]. The specific contribution offered here is the conjunction of the following ingredients in the quiet phase of Section [5](#sec:quiet):

- one fixed route per endpoint pair, rather than a count over all routes (Lemma L06);

- orientation of each route by the larger initial ternary degree, and weighting by the inverse of that degree, frozen for the phase (L06);

- a single deterministic affine margin, selected by exhaustive argmax over exact integer weights, in place of a probabilistic argument (L07, L09);

- trimming at *both* endpoint loads, the source side controlled by the quiet-state common-neighbour bound and the destination side by the orientation (L08, L09);

- persistence of a marked route through the migration of its target from the second interior to the far endpoint, so that a route surviving the B2-to-B3 transition is not discarded (L10).

The contribution of the extension C65-G of Section [12](#sec:gain) is the transport of this entire upper-bound argument to complete-matching strong shadows, including the corrected adjacent-pair branch (G04) and exact lifting (G03). Whether either conjunction is genuinely new we cannot certify; see item 5 of Section [14](#sec:limits). We note only that no lower-bound hypothesis is used anywhere in the upper-bound proof: ETH appears above solely to locate the result against a barrier, and removing it would not affect Theorem [1](#thm:main).

### What is machine-checked, and what that means

The development formalises the algorithm as an executable program, its correctness, and the running-time bound, and the Lean kernel accepts the result. Concretely, the following are theorems in the accompanying development, not claims about it:

- the program terminates on every canonical input of diameter at most three, and its answer is a valid colouring whenever it returns one (soundness);

- it returns some colouring exactly when one exists (completeness, stated as an iff, so that a trivially rejecting program cannot satisfy it);

- its answer is unique and its execution deterministic;

- the number of charged machine steps obeys the bound of Theorem [1](#thm:main), with the explicit constants of Theorem [3](#thm:compiled);

- the same four properties hold for the generalized algorithm C65-G of Section [12](#sec:gain) on binary forbidden-pair instances whose strong shadow has diameter at most three, with the same weight coefficient and a smaller polynomial degree.

Kernel acceptance guarantees that the proofs are correct *relative to the stated definitions*. It does not guarantee that the definitions formalise the intended problem. That judgement cannot be delegated to a proof assistant, and so Section [2](#sec:prelim) gives every definition the main statement depends on, in full and in Lean’s own syntax, short enough to be read and checked by hand. We regard this as the substantive part of the verification claim, and a reader sceptical of the whole enterprise should start there.

Throughout, each lemma is followed by the Lean declarations that discharge it. Six lemmas — L01, L14, G01, G02, G05 and G06 — are formalised only in part; these are marked <span class="smallcaps">Lean (partial)</span> and the remaining Lean obligation is named. The conventional binary cost transfers for L14, G05 and G06 are proved in Appendix [A](#sec:binary-appendix). Section [13](#sec:lean) summarises the audit.

### Organisation

Section [2](#sec:prelim) fixes the problem, the representation and the measure, and Section [3](#sec:param) the integer parameters, with their certified relation to the real quantities of the analysis. Sections [4](#sec:prelimrules) to [7](#sec:recurrence) contain the argument: closure and terminal cases with the four preliminary branching rules (§[4](#sec:prelimrules)), the quiet phase (§[5](#sec:quiet)), the macro-phase (§[6](#sec:macro)) and the recurrence (§[7](#sec:recurrence)). Section [8](#sec:algorithm) states the algorithm as pseudocode and Section [9](#sec:bits) its bit complexity and witness reconstruction. Section [10](#sec:model) defines the cost model and Section [11](#sec:composition) carries out the composition to the compiled theorem. Section [12](#sec:gain) gives the extension C65-G, Section [13](#sec:lean) the formal verification, and Section [14](#sec:limits) the limitations. Appendix [A](#sec:binary-appendix) gives the conventional binary simulation.

<a name="sec:prelim"></a>

## Problem, representation and measure

### The problem, as formalised

The following are the definitions on which Theorem [1](#thm:main) rests. Lean’s logical symbols ($\forall,\exists,\wedge,\neg,\neq,\to$) are transliterated into ASCII here for typesetting; the sources use the symbols. Colours are $D=\{0,1,2\}$, which is a relabelling of $\{1,2,3\}$ in the original manuscript. A list assignment is a predicate and a colouring a total function:

    abbrev Color      := Fin 3
    abbrev Coloring n := Fin n -> Color
    abbrev Lists n    := Fin n -> Color -> Prop

A graph is a symmetric irreflexive relation, so loops and directed artefacts are excluded by construction:

    structure Graph (n : Nat) where
      Adj    : Fin n -> Fin n -> Prop
      symm   : forall {u v}, Adj u v -> Adj v u
      irrefl : forall u, not (Adj u u)

Validity is exactly list colouring: each vertex takes a colour from its own list, and adjacent vertices differ.

    def Valid (G : Graph n) (L : Lists n) (f : Coloring n) : Prop :=
      (forall v, L v (f v)) and (forall u v, G.Adj u v -> f u != f v)

The diameter hypothesis is Mathlib’s walk predicate on the induced `SimpleGraph`, not a derived numerical quantity:

    def DiameterAtMostThree (G : SimpleGraph a) : Prop :=
      forall u v, exists p : G.Walk u v, p.length <= 3

Nothing in these definitions refers to the algorithm, to a cost model, or to a colouring assumed to exist. In particular `Valid` quantifies over all adjacent pairs, so a program that colours only part of the graph cannot satisfy the soundness statement, and the completeness statement is an equivalence, so a program that always rejects cannot satisfy it either.

A vertex is *ternary*, *binary* or a *singleton* when its list has three, two or one elements. “Binary” never means a deleted vertex. All statements concern deterministic worst-case decision and reconstruction; an unsatisfiable instance requires exhausting every necessary branch. No claim is made about counting solutions.

### Representation

Lists are given explicitly as a list of permitted pairs, with $\mathtt{sem}\,s\,v\,c=((v,c)\in s)$ for $\mathtt{State}\,n=\mathtt{List}(\mathtt{Fin}\,n\times\mathtt{Color})$. Writing $v$ for the number of vertices, $e$ for the number of physical edge entries and $L$ for the number of physical list entries, a representation is *canonical* when

    def Canonical19 (p : Problem18) : Prop :=
      p.state.length <= 3 * p.vertices and
      p.graph.edges.length <= p.vertices * p.vertices

Occurrences are charged individually, duplicates included: the cost proofs do not silently deduplicate the input. We write $S=v+e+L+1$ for the *structural size*; $S$ is not a byte or bit length, and the encoded input weight $W=\mathtt{inputWeight15}(\mathtt{graphInputValue15}(G,s))$ is a separate quantity, bounded and paid for separately in Section [11](#sec:composition). The header $v$ is a binary natural, not a unary field, so padding the header cannot buy time. No inequality $S\le W$ is inferred from the coincidence of weight bounds for different encodings, and the main runtime theorem is not extended to $L>3v$ or $e>v^2$ by the input-weight lemma alone.

The manuscript on which this account is based measures in the encoded input length $n$, whereas the compiled theorem is stated in $v$ under `Canonical19`. Appendix [A](#sec:binary-appendix) fixes the bit encoding and writes its length as $L$ locally, distinct from the physical list-entry count $L$ in this section. The diameter promise yields $v\le L+1$ through distinct physical records witnessing the edges of a spanning tree. The canonical length bounds also give $L\le\mathrm{poly}(v+1)$. The appendix charges the parser and gives separate sufficient degrees in the binary model. The degree $10320$ in Theorem [3](#thm:compiled) is the ordinary RAM degree.

### The measure and the potential

Unit propagation (“closure”) repeatedly deletes from a list any colour that is forced elsewhere by a singleton neighbour. Put

$$
N=\mu(\operatorname{saturate}(G,s)),
$$

the number of ternary vertices after closure, which is `articleMeasure18`. The analysis runs on

    def logTwo (m : Real) : Real := Real.log (m+2) / Real.log 2
    def psi    (m : Real) : Real := Real.sqrt (m * logTwo m)
    def weight (A m : Real) : Real := (2 : Real) ^ (A * psi m)

so that $\Psi(m)=\sqrt{m\log_2(m+2)}$ and $W_A(m)=2^{A\Psi(m)}$. The shape $\sqrt{m\log m}$ is what the branching rules of Section [4](#sec:prelimrules) can sustain; Section [14](#sec:limits) explains why the logarithm is not an artefact of slack in the accounting.

<a name="sec:param"></a>

## Parameters

The analysis is carried out with real quantities, but the program computes integers. We give both, and the certificates relating them. Let $m$ be the number of ternary vertices of the current state. The manuscript uses

$$
\ell=\log_2(m+2),\qquad q=C\sqrt{m\ell},\qquad
  \Delta=\lceil m/q\rceil,\qquad E=\lceil c_0m\ell/q\rceil
$$

with $C$ a sufficiently large absolute constant and $c_0\ge1$ fixed. The implementation fixes $C=32$ and $c_0=1$, and replaces these by integer expressions:

    def ell (m : Nat) : Nat := Nat.log2 (m+2) + 1
    def q (C m : Nat) : Nat := C * (Nat.sqrt (m * ell m) + 1)
    def delta (C m : Nat) : Nat := m ceildiv q C m
    def longThreshold (C m : Nat) : Nat := (m * ell m) ceildiv q C m
    def cutoff (m P Q : Nat) : Nat := (P * Q) / (8 * m)
    def rate (m P Q : Nat) : Rat := (cutoff m P Q : Rat) / P
    def constantC18 : Nat := 32

Here `ceildiv` is Lean’s $\lceil\cdot/\cdot\rceil$ on naturals. None of these is asserted to be *equal* to its real counterpart; the rounding is controlled by two-sided bounds. Writing $q_{18}$, $\Delta_{18}$, $E_{18}$ for the instances at $C=32$: <a name="eq-ell"></a><a name="eq-q"></a><a name="eq-deltascale"></a><a name="eq-Escale"></a>

$$
\begin{aligned}
  \log_2(m+2)&\le\ell(m)\le2\log_2(m+2), \\
  32\,\Psi(m)&\le q_{18}(m)\le128\,\Psi(m)\qquad(m>0), \\
  \tfrac1{4C}&\le\Delta(C,m)\,\Psi(m)/m, \\
  \log_2(m+2)/(4C)&\le E(C,m)\,\Psi(m)/m. 
\end{aligned}
$$

Inequalities ([3](#eq-deltascale)) and ([4](#eq-Escale)) are what the recurrence of Section [7](#sec:recurrence) consumes: the first says a $\Delta$-loss buys a constant amount of potential, the second that an $E$-loss buys a logarithmic amount.

**Lean.** `C65Parameters17.ell`, `.q`, `.delta`, `.longThreshold`, `.cutoff`, `.rate`; `C65Quantitative18.constantC18`, `.q18`, `.delta18`, `.longThreshold18`. Bounds: `logTwo_le_ell`, `ell_le_twice_logTwo`, `q_real_bounds`, `q18_real_bounds`, `delta_potential_scale`, `long_potential_scale`, with rounding controlled by `ceil_cover` and `ceil_upper`.

The parameters are certified *simultaneously* rather than independently, which matters because the rules of Section [4](#sec:prelimrules) interact through them. For $C\ge32$, $q<m/10$ and a prime $P$ with $m<P\le2m$, the single theorem `simultaneous_parameters` gives at once

$$
0<\ell,\quad 16\le q,\quad \Delta\le E,\quad
  \tfrac{q}{16m}\le\mathrm{rate}\le\tfrac{q}{8m},\quad
  \mathrm{rate}\cdot\Delta\le\tfrac14,\quad
  4\,\mathrm{cutoff}\le q\le16\,\mathrm{cutoff},
$$

together with the large-state condition $8(1+\Delta^2+6E+6\Delta E)\le m$. The fourth and fifth of these are the manuscript’s $p=\Theta(q/m)$ and $p\Delta\le1/2$, here tightened to $1/4$; the last is the quiet-state counting hypothesis of Lemma L06. Thresholds are recomputed only at recursive-state boundaries, never inside a frozen phase. The loss fraction and the global exponent are also concrete:

    def phaseFraction18  : Rat  := 1/8192
    def longFraction18   : Rat  := 1/6144
    def globalExponent18 : Real := 1073741824

The first is the $\eta$ of Lemma L11 and must not be confused with the second; the third is the exponent $A$ of $W_A$, fixed once and not chosen per instance. Below an absolute base threshold, detected by the test $q\ge m/10$, the algorithm enumerates directly.

**Lean.** `C65Parameters17.simultaneous_parameters`; `C65Quantitative18.phaseFraction18`, `.longFraction18`, `.primeValue18`, `.sampleRate18`; `C65PhaseEnvelope18.globalExponent18`.

<a name="sec:prelimrules"></a>

## Closure, terminal and the preliminary rules

<div class="lemL">

**Lemma 1** (L01 — Closure and the binary terminal). *Propagate a singleton $\{c\}$ by deleting $c$ from the lists of all its neighbours; repeat until no deletion is possible, and reject if a list becomes empty. Each deletion is forced in every satisfying assignment, so closure preserves exactly the set of satisfying assignments, and it terminates because there are at most three deletions per vertex. All vertices and edges are kept in the ambient graph, singletons and binaries included. In a non-rejected closed state, no singleton is adjacent to a ternary vertex.*

*When $m=0$, encode each binary list by one Boolean variable and each singleton by a constant; for every edge and every forbidden simultaneous assignment add the corresponding clause of at most two literals, handling constants and empty clauses explicitly. Satisfiability and a witness are then decided in polynomial time. This works for arbitrary binary forbidden-pair constraints, not only inequality. A terminal with $m$ below a fixed absolute constant instead enumerates its at most $3^m$ ternary assignments and applies the binary terminal.*

</div>

**Lean (partial).** `Exec.saturate_spec` (`Executable`); `Gain.close_spec` (`C65GainClosure17`); `Gain.terminal_complete`, `Gain.terminalSATC_polynomial` (`C65GainTerminal17`); `TwoSAT.solveFullC_polynomial` (`SATFullSolverCost`). *Missing clause:* the manuscript describes the binary terminal via the implication graph and its strongly connected components. The certified terminal instead reduces to a binary formula and calls `TwoSAT.solveFullC`, which proceeds by variable elimination and canonicalization. The semantic and polynomial conclusions are proved; the SCC algorithm itself is not formalised in this closure. Solving the same problem within the same polynomial bound is not the same algorithm, and we do not claim it is.

<div class="lemL">

**Lemma 2** (L02 — Guarded contraction). *If two distinct nonadjacent ternary vertices $u,v$ are restricted to equal colours, identify them, intersect their lists, retain the union of their incident constraints and record the identification. Every solution of the restricted instance is represented by exactly one solution of the quotient, and conversely by copying the representative’s colour. A loop must be checked, and in ordinary colouring a loop is contradictory. Every old path projects to a walk no longer than itself, so the quotient ambient diameter does not increase, and the number of ternaries drops by at least one. A contraction inside an equality branch is not an unconditional equivalence of the parent: the other branches must be retained.*

</div>

**Lean.** `Solver18.equality_trial_complete18`, `.equality_trial_admissible18`, `.equality_trial_measure18` (`C65SolverQuotient18`); `Gain.guardedSolutionEquiv`, `Gain.quotient_shadow_diameter` (`C65GainQuotient17`).

At the start of a recursive state, close the lists and put $T=\{v:|L_v|=3\}$, $m=|T|$ and $H=G[T]$, writing $d(x)$ for the degree of $x$ in $H$. The rules below use the parameters of Section [3](#sec:param). Their eligibility is a single decidable predicate:

    def Eligible18 (G : EGraph n) (s : State n) : Choice18 n -> Prop
      | .b1 v   => delta18 (mu s) <= degreeU G s v
      | .b2 v   => Ternary s v and longThreshold18 (mu s) <= destCount G s v
      | .b3 v   => Ternary s v and longThreshold18 (mu s) <= dest3Count G s v
      | .b4 v z => Ternary s v and Ternary s z and v != z and
          (if G.graph.Adj v z then delta18 (mu s) else longThreshold18 (mu s))
            <= b4Count G s v z

Note the asymmetry in the last clause: an adjacent pair is eligible at the smaller threshold $\Delta$, a nonadjacent pair only at $E$. Section [12](#sec:gain) shows that the generalized rule cannot use the smaller threshold.

<div class="lemL">

**Lemma 3** (L03 — B1: high ternary neighbourhood). *If any ambient vertex has at least $\Delta$ neighbours in $T$, branch on each colour in its list. The pivot need not itself be ternary, and no condition on its own list is needed; a singleton with such a neighbour cannot occur in a closed non-rejected state. In each surviving branch the fixed colour removes at least one value from every one of those ternary neighbours. Hence there are at most three children, each of loss at least $\Delta$.*

</div>

**Lean.** `Preliminary18.preliminary_cover18`, `.preliminary_straight_progress18` (`C65PreliminaryContracts18`); `.b1_children_budget18` (`C65PreliminaryBudgets18`); `Gain.Phase18.b1Gain_progress18` (`C65GainPreliminary18`).

<div class="lemL">

**Lemma 4** (L04 — B2 and B3: distinct targets through short lists). *Consider paths of length two (B2) or three (B3) that start at a ternary $v$, end at distinct ternary targets, and have all interior vertices binary. Each target has a witness path and an initial colour of $v$ such that pinning that colour either yields a contradiction or reduces the target’s list. For a length-two path with interior list $\{a,b\}$, pinning $a$ forces $b$ at the interior. For a length-three path with equal interior lists, alternating propagation forces both interiors. For different interior lists, write them as $\{a,b\}$ and $\{b,c\}$ with $a,b,c$ distinct; pinning $a$ forces $b$ and then $c$, and the final ternary loses the last forced colour. Additional edges cannot invalidate the deduction: they either preserve it or cause a contradiction.*

*If at least $E$ distinct targets are available, choose one witness per target. By pigeonhole one initial colour serves at least $E/3$ of them. Branch on fixing that colour, giving a long child of loss at least $E/3$ unless rejected, against deleting it, giving a short child of loss at least one. The two branches cover all solutions. One counts *targets*, not paths and not propagations.*

</div>

**Lean.** `Collective.collective_branch_contract` (`C65Collective17`); `Persistence.phase_branch_coverage` (`C65Persistence17`); `Preliminary18.b2_children_budget18`, `.b3_children_budget18` (`C65AsymmetricDispatch18`); `Gain.strong_binary_path2_pin`, `.strong_binary_path3_pin` (`C65GainPaths17`).

<div class="lemL">

**Lemma 5** (L05 — B4: common-neighbour union). *For distinct $v,s\in T$ define

$$
U(v,s)=N_G\bigl(N_G(v)\cap N_G(s)\bigr)\cap T,
$$

the neighbourhood of a set being the union of its members’ neighbourhoods. If $v,s$ are adjacent and $|U(v,s)|\ge\Delta$, branch over the at most six distinct-colour pairs. If they are nonadjacent and $|U(v,s)|\ge E$, also retain a single equality branch via L02. In every unequal branch each common neighbour loses two distinct colours and so becomes a singleton or causes a contradiction; its ternary neighbours in $U(v,s)$ then lose a colour, or have already ceased to be ternary. The long losses are therefore $\Delta$ and $E$ respectively, and the equality branch loses at least one. List restrictions and branch coverage remain exact even when additional edges create contradictions.*

</div>

**Lean.** `Preliminary18.Eligible18` (`C65Preliminary18`); `.preliminary_cover18`, `.preliminary_straight_progress18` (`C65PreliminaryContracts18`); `.b4_nonadjacent_children_budget18` (`C65AsymmetricDispatch18`).

<a name="sec:quiet"></a>

## The quiet phase

Call a state *quiet* when no preliminary rule applies. The difficulty is that a quiet state may have no high-degree pivot and no short binary-interior path, so progress must come from the global geometry forced by diameter three. The lemmas of this section depend on the *ambient* diameter and on retaining that geometry through list reductions; they do not assume that $H$ itself has diameter three.

<div class="lemL">

**Lemma 6** (L06 — Abundance of all-ternary routes). *Suppose no preliminary rule applies, so all degrees into $T$ are below $\Delta$ and $|U(v,s)|<E$ for all distinct ternaries (for adjacent pairs use $\Delta\le E$). Fix a ternary $v$ and classify a shortest ambient path of length at most three to each other ternary. Its interior cannot contain a singleton, because each interior of such a path is adjacent to one of the two ternary endpoints. The destinations reached by a path of length at most two lying entirely in $H$ number $O(1+\Delta^2)$; those reached by B2 or B3 with binary interiors number $O(E)$; and each of the two mixed length-three cases, binary then ternary or ternary then binary, yields at most $E\Delta$ destinations, by applying the B2 bound and the degree bound in either order. Hence at most

$$
O\bigl(m(1+\Delta^2+E+\Delta E)\bigr)
$$

ordered pairs are exceptional. For fixed $c_0$ and large $m$ one has $\Delta E=O(m/C^2)$, the leading product being $c_0m/C^2$, and the remaining terms are likewise bounded by an arbitrarily small fixed fraction of $m$ per source once $C$ and then the base threshold are large enough. A positive constant fraction of unordered pairs therefore admits a simple length-three path entirely in $H$.*

*For each such pair choose one path by deterministic polynomial search and orient it as $v-a-b-w$ with $d(a)\ge d(b)$, breaking ties deterministically. Let $\mathcal P$ be this collection, $M=|\mathcal P|=\Omega(m^2)$, and set $\lambda(P)=1/d(a)$; in particular $d(a)\ge2$. Endpoint pairs are not duplicated. Fix the paths, orientations, degrees and weights for the duration of the phase.*

</div>

**Lean.** `C65.Geometry17.local_selected_abundance` (`C65LocalGeometry17`); `.selected_endpoint_injective`, `.selected_orientation` (`C65Geometry17`); `Parameters18.quantitative18` (`C65Quantitative18`).

<div class="lemL">

**Lemma 7** (L07 — Polynomial seed family and first moment). *Label the $m$ ternaries by distinct residues modulo a prime $P$ with $m<P\le2m$, which exists by Bertrand’s postulate. For large $m$ choose an integer $j=\Theta(q)$ with $p=j/P=\Theta(q/m)$ and $p\Delta\le1/2$. Enumerate the affine bijections $t\mapsto At+B$ on the prime field with $A\ne0$; the sampled set $S$ consists of the vertex labels mapped into the first $j$ residues. There are $P(P-1)=O(m^2)$ seeds and $|S|\le j$. For uniform seeds each label has inclusion probability $p$, and two distinct labels have joint inclusion probability $j(j-1)/(P(P-1))\le p^2$.*

*Mark the path $v-a-b-w$ when $S$ meets $N_H(a)\setminus\{v\}$; excluding $v$ is required for the common-neighbour bound of L08. The number $h=d(a)-1$ of eligible labels satisfies $d(a)/2\le h\le\Delta$, and inclusion–exclusion through order two gives

$$
\tfrac12ph\;\le\;\Pr(P\text{ is marked})\;\le\;ph,
$$

the lower bound being at least $ph-\binom h2p^2$ together with $p\Delta\le1/2$. The expected marked weight of a path is therefore $\Theta(p)$, and the total marked weight $W$ satisfies $\mathbb EW=\Omega(Mp)=\Omega(m^2p)$. These expectations are finite averages over an explicitly enumerable family: no random oracle and no unknown colouring is involved.*

</div>

**Lean.** `bijective_single_count17`, `bijective_pair_count17`, `bijective_sample_size17` (`C65Affine17`); `marked_inverse_mass_bounds17` (`C65Weighted17`); `Parameters18.primeValue18_spec` (`C65Quantitative18`); `C65.Parameters17.simultaneous_parameters`. In the sources the rate is `sampleRate18 m = cutoff18 m / primeValue18 m`, and the hypothesis $p\Delta\le1/2$ appears as $\mathrm{rate}\cdot\Delta\le1/4$.

<div class="lemL">

**Lemma 8** (L08 — Endpoint loads and the second moment). *Fix an endpoint $u$ in one role, source or destination, and let $k_u$ be the number of paths in that role. For a possible sample label $s$ let $r_s$ be the total weight of the paths for which $s$ is eligible, and put $Y_u=\sum_sr_s\mathbf1_{s\in S}$; let $X_u$ be the total weight of marked paths at $u$ in that role. A marked path is counted once in $X_u$ but may have several eligible sampled labels, so $X_u\le Y_u$; and $\sum_sr_s\le k_u$ because each path contributes $(d(a)-1)/d(a)\le1$.*

*For a fixed source $v$ and eligible label $s\ne v$, each first interior $a$ is a common neighbour of $v$ and $s$, and each second interior $b$ lies in $U(v,s)$, with fewer than $E$ choices. For fixed $b$ there are at most $d(b)$ distinct destinations $w$, each path having weight $1/d(a)\le1/d(b)$ by the orientation, and no destination is counted twice for this source. Hence $r_s\le E$ in the source role. For a fixed destination $w$ and label $s$, each first interior $a$ lies in $N_H(s)$, giving fewer than $\Delta$ choices, and for fixed $a$ at most $d(a)$ sources are possible with total weight at most one; hence $r_s\le\Delta$ in the destination role.*

*Expanding the square with the pairwise inclusion bound of L07,

$$
\mathbb E[X_u^2]\le\mathbb E[Y_u^2]\le p^2k_u^2+p\max(E,\Delta)k_u .
$$

In each role $k_u\le m$ and $\sum_uk_u=M$. Since $\max(E,\Delta)=O(mp)$, the sum of second moments over both roles is $O(mMp^2)=O(m^3p^2)$. Writing $D_u$ for the total marked weighted degree in both roles, $(x+y)^2\le2x^2+2y^2$ gives the same order for $\mathbb E\sum_uD_u^2$. Independence between paths is never assumed.*

</div>

**Lean.** `C65.Geometry17.source_marker_coefficient`, `.destination_eligible_mass_bound` (`C65EndpointLoads17`); `affine_weighted_second_moment17` (`C65Weighted17`); `endpoint_energy_mean17` (`C65SampleEnergy17`).

<div class="lemL">

**Lemma 9** (L09 — Deterministic trimming). *For each seed compute the initial marked weighted degrees and delete every marked path incident to a vertex with $D_u>D_0$, where $D_0=Kmp$ for an absolute constant $K$. The weight lost is at most

$$
\sum_{u:D_u>D_0}D_u\;\le\;\frac1{D_0}\sum_uD_u^2 ,
$$

so the expected loss is $O(m^2p/K)$. Choosing $K$ large enough relative to the constant of L07, a seed exists whose retained mass is at least $cm^2p$ for a constant $c>0$ and all of whose retained endpoint degrees are at most $D_0$. Select the seed maximizing retained mass by exhaustive polynomial enumeration. The procedure depends only on the current state, never on the colours of any solution. The retained paths and their initial weights are then frozen.*

</div>

**Lean.** `trim_loss_square17`, `bestSeed_average17` (`C65Trimming17`); `trim_seed_from_moments17` (`C65SeedSelection17`); `concrete_good_sample17` (`C65GoodSample17`); `IntegerWeights18.pure_integer_seed_eq18` (`C65IntegerWeights18`). The constant is concrete: `chooseGoodSeed17` instantiates the cutoff as $64\,m\,(j/P)$, so $K=64$.

<a name="sec:macro"></a>

## The macro-phase

<div class="lemL">

**Lemma 10** (L10 — Marking creates a binary first interior). *Enumerate every assignment of admissible colours to $S$, at most $3^{O(q)}$ choices, and propagate singletons. Every marked first interior $a$ has a sampled neighbour in $H$ and therefore loses a colour, unless the branch is rejected. Call a retained path *live* while both its original endpoints remain ternary. On a live path $a$ cannot be a singleton, being adjacent to $v$, and $b$ cannot be a singleton, being adjacent to $w$; hence $a$ is binary and $b$ is binary or ternary. If $b$ is ternary the path supplies a B2 target $b$ via $a$; if $b$ is binary it supplies a B3 target $w$ via $a,b$.*

*The transition of the second interior from ternary to binary is a *migration of the target*, not a reason to discard the path. During the phase use only list restrictions and singleton closure: no contraction or deletion that would change the frozen geometry, weights or paths. Retire a path only when one of its endpoints ceases to be ternary, or reject the branch on contradiction.*

</div>

**Lean.** `Persistence.marked_live_route`, `.target_migration`, `.target_never_moves_back` (`C65Persistence17`).

<div class="lemL">

**Lemma 11** (L11 — Surviving mass and distinct targets). *Fix a constant $\eta<c/(2K)$. Before the total number of lost ternaries reaches $\eta m$, counting the losses from the initial sampled pins, the mass of retired paths is at most $\eta mD_0$, so at least $(c/2)m^2p$ mass remains live. Consequently some source $v$ has outgoing live mass $\Omega(mp)=\Omega(q)$.*

*At that source, all live paths currently using B2 with the same target $b$ have total weight at most one, since at most $d(b)$ distinct original destinations occur and each weight is at most $1/d(b)$; and each live path using B3 has its own original destination and weight at most one. A vertex may occur as a target in both categories, so the load charged to any one target is at most two, and there are $\Omega(q)$ distinct targets. Choose one witness per target; by L04 some colour of the ternary source reduces at least a third of them. Fix it in one child, with loss $\Omega(q)$ or a contradiction, or delete it in the other, with loss at least one. Every selection is a deterministic polynomial scan of the frozen data and the current lists.*

*Stop the phase as soon as the loss reaches $\eta m$, or a terminal is reached; a successful recursive exit has at most $(1-\eta)m$ ternaries. The proof never requires guessing which sampled colour assignment is correct.*

</div>

**Lean.** `Survival.surviving_mass` (`C65Survival17`); `Persistence.migrated_target_load_le_two` (`C65TargetLoads17`); `Macro.surviving_phase_progress` (`C65PhaseInvariant17`); `Controller18.Certified18.exit_spec` (`C65PhaseCoverage18`), whose conclusion is literally $\mu(\text{initial})<8192\cdot\mathrm{lost}$, that is $\eta=1/8192$.

<div class="lemL">

**Lemma 12** (L12 — Counting all phase alternatives). *Along a fixed sampled assignment the binary decision sequence has length at most $m$ and at most $O(m/q)+1$ long moves, including a possible final rejected long move. The choice of pivot, colour and tie-breaking is deterministic in each state, so a sequence is specified by its length together with the positions of its long moves, giving at most

$$
m^{O(1+m/q)}
$$

sequences after the absolute small-state convention. This also bounds the number of internal nodes up to a polynomial factor, and contradictory sampled assignments and branches are included. Hence the number of operations or exits generated by the phase, apart from polynomial work per event, has logarithm <a name="eq-balance"></a>

$$
O\Bigl(q+\bigl(1+\tfrac mq\bigr)\log_2(m+2)\Bigr)=O(\Psi(m)),
$$

the equality using $q=C\Psi(m)$, which is ([2](#eq-q)). Counting only surviving exits would omit real work, and no additional polynomial per level is hidden in the count.*

</div>

**Lean.** `Controller18.actual_tree_trace_bound18` (`C65TreeCounting18`); `Analysis18.trace_envelope_subexponential18` (`C65PhaseEnvelope18`); `Controller18.forest_coverage18` (`C65PhaseCoverage18`).

Equation ([5](#eq-balance)) is where the exponent of Theorem [1](#thm:main) comes from, and it explains the shape of $\Psi$. The sampled assignments cost $q$ in the exponent, while the positions of the long moves cost $(m/q)\log_2(m+2)$; balancing the two forces $q=\Theta(\sqrt{m\log_2(m+2)})$, and at that value both terms equal $\Theta(\Psi(m))$. The logarithm inside the square root is thus a consequence of having to record *where* the long moves occurred, not of slack in the accounting.

<a name="sec:recurrence"></a>

## The recurrence

<div class="lemL">

**Lemma 13** (L13 — Recurrence closure). *Put $w(m)=2^{A\Psi(m)}$ for a sufficiently large fixed $A$. For large $m$, elementary monotonicity and finite-difference estimates give

$$
\Psi(m)-\Psi(m-1)=\Omega\bigl(\Psi(m)/m\bigr),\qquad
  \Psi(m)-\Psi(m-t)=\Omega\bigl(t\Psi(m)/m\bigr)\quad(1\le t\le m/2),
$$

using the value at $t=m/2$ when $t>m/2$, together with $\Psi((1-\eta)m)\le\sqrt{1-\eta}\,\Psi(m)$. By ([3](#eq-deltascale)) and ([4](#eq-Escale)), $\Delta\Psi(m)/m=\Omega(1)$ and $(E/3)\Psi(m)/m=\Omega(\log(m+2))$, with constants depending on the fixed $C,c_0$ and on ([1](#eq-ell)).*

*For B1 and ordinary adjacent B4, a constant number of long children of loss $\Delta$ is paid for by increasing $A$. For B2, B3 and nonadjacent B4, the single unit-loss child leaves slack

$$
1-\frac{w(m-1)}{w(m)}=\Omega\bigl(\Psi(m)/m\bigr),
$$

whereas each of at most six long children of loss at least $E/3$ contributes a ratio at most $(m+2)^{-aA}$ for a fixed $a>0$; choose $A$ so that their sum fits the slack. All of this concerns sufficiently large $m$, the base case absorbing finitely many exceptions.*

*For the macro-phase, write the number of its recursive exits and internal terminals as at most $2^{B\Psi(m)}$ after absorbing polynomial counting factors into the exponent. Each recursive exit has weight at most $2^{A\sqrt{1-\eta}\Psi(m)}$, so choosing

$$
A\bigl(1-\sqrt{1-\eta}\bigr)>B
$$

makes the combined weight of exits at most $w(m)$, rejected or directly resolved exits being given unit terminal weight. Local work inside a phase, seed and path generation included, is at most $\mathrm{poly}(n)2^{B\Psi(m)}$ and hence at most $\mathrm{poly}(n)w(m)$ with the same constants.*

*Use the tree of *recursive states*, one macro-phase being one expansion, assign a weight to every node and apply conservation of weight per level. Every nonterminal recursive edge strictly decreases $m$, so there are at most $N+1$ levels and the total mass over all levels is at most $(N+1)w(N)$. Charge polynomial ordinary work and the already bounded macro-phase work at each node to its weight; terminal base work is polynomial with a fixed constant factor. This gives the total bound $n^{O(1)}2^{O(\Psi(N))}$, unsatisfiable instances included, rather than multiplying a polynomial factor through a recurrence.*

</div>

**Lean.** `Analysis.psi_finite_drop` (`C65Potential17`); `Analysis18.macro_envelope_conservation18` (`C65PhaseEnvelope18`); `Solver18.article_vertex_event_bound18` (`C65GlobalBound18`); `Analysis20.full_run_absorption20` (`C65FullEnvelopeOverhead20`); `c65_time_bound` (`C65TimeBound20`). The choice $A(1-\sqrt{1-\eta})>B$ is the theorem `Analysis18.phase_contraction_slack18`, literally $\mathtt{phaseExponent18}+1\le\mathtt{globalExponent18}\cdot(1-\sqrt{1-1/8192})$.

<a name="sec:algorithm"></a>

## The algorithm

    Solve(state):
        close all singleton lists; reject an empty list
        if no ternaries: solve the binary terminal and lift a witness
        if m is in the absolute base range: enumerate and use the terminal
        compute integer-rounded q, Delta, E from current m
        if any B1, B2, B3, B4 applies:
            deterministically choose one applicable rule and its witnesses
            solve every required child until a valid witness is found
            lift the witness if a quotient was used; otherwise return UNSAT
        else:
            construct unique oriented paths and inverse-degree weights
            enumerate affine seeds and select the best trimmed sample
            for every assignment to the sample:
                close lists; discard only a proven contradiction
                explore the frozen short/long phase until a terminal
                    or a fractional loss; call Solve on recursive exits
                lift any witness found
            return UNSAT if all alternatives have been rejected

The closed executable form of this procedure, as a fixed first-order program with explicit queries, propagation, selectors, phase forest, quotient and reconstruction frames, is `OrdinaryControl20.article_control_closed_execution20`; its entry point is $9509$ and its return is exactly $\mathtt{answerVal20}(\mathtt{articleSolve18}\,G\,s)$.

<a name="sec:bits"></a>

## Bit complexity and reconstruction

<div class="lemL">

**Lemma 14** (L14 — Bit complexity and reconstruction). *The input encoding must include lists, all edges and all additional constraints, with finite labelled vertices and explicit constant-size tables per pair. Graph searches, singleton closure, rule recognition, path selection, target counting, the binary terminal and contraction are polynomial per counted event. The prime of L07 is found by testing integers between $m$ and $2m$ by trial division, which is polynomial in the physical input size. The weights $1/d(a)$ may be compared exactly over the common denominator $m!$, of bit length $O(m\log(m+2))$; alternatively round each down to the nearest power of two, which lies between $1/(2d(a))$ and $1/d(a)$, losing only a constant factor in the lower bounds while preserving the upper bounds, with dyadic denominator at most $2m$. Integer logarithms, integer square roots and fixed rational constants avoid treating real arithmetic as a unit-cost oracle. Store the branch restrictions and contraction maps, solve the final binary instance, and lift the colour assignment in reverse order, verifying every original list and constraint. The number and size of stored states and maps are polynomial per event, and reconstructing one witness is polynomial along a path.*

</div>

**Lean (partial).** `IntegerWeights18.route_exact18`, `.mass_binary18` (`C65IntegerWeights18`); `InputBounds20.graph_input_bits_canonical20` (`C65InputBounds20`); `OrdinaryControl20.article_initialized_RAM_bound20` (`C65OrdinaryRAMCosts20`); `c65_time_bound` (`C65TimeBound20`). *Certification scope.* Priced RAM: formally verified in Lean. Binary simulation: conventional mathematical proof. Full binary Lean certification: pending. See Appendix [A](#sec:binary-appendix). The SCC implementation and the operational equivalence of the historical Python reference remain outside the Lean certificate.

<a name="sec:model"></a>

## The cost model

The bound of Theorem [3](#thm:compiled) is a statement about an explicit machine, and the choice of machine is part of the claim. The first-order operational language has explicit calls, environments and lists, scalar tariffs sensitive to binary size, and a memory/reference simulation. The scalar tariff is

    def scalarCost (op : BinOp) (a b : Nat) : Nat :=
      1 + (a.size + b.size + (evalOp op a b).size + 1) ^ 3

so arithmetic on large numbers is charged cubically in the operand bit sizes and nothing is a unit-cost big-integer operation. Lookup, comparison, copying, allocation, vertex scans and reconstruction are all charged. Binary header operations are charged, and no $O(\log v)$-bit word bound is assumed for accumulated counters or for the factorial weights of L14. `C65CatalogTransport20` pays the catalogue lookup slowdown: preserving a return value does not entitle one to preserve time.

Two exclusions deserve emphasis, since they are the usual way such a claim goes wrong. No arbitrary Lean function is accepted as a free instruction: there is no opcode that evaluates a mathematical function in one step. And the event observer used in the analysis is *not* supplied to the executable program; the program does not receive, and cannot consult, the quantity that bounds its own cost. The real-valued lemmas of the analysis do not make real arithmetic an executable instruction: the implementation uses the integer parameters of Section [3](#sec:param), related to the real quantities by two-sided bounds rather than by literal equality.

<a name="sec:composition"></a>

## From the event bound to the compiled theorem

<div id="thm:compiled" class="theorem">

**Theorem 3** (Compiled numerical specialization). *There is an absolute $K>0$ such that on canonical physical inputs of diameter at most three the deterministic initialized tariffed machine decides and reconstructs list 3-colourings within

$$
K(v+100)^{10320}\,2^{128849018880\,\Psi(N)} .
$$

The degree is fixed independently of the input.*

</div>

This is the compiled Lean theorem `c65_time_bound`. The two constants are deliberately loose accounting bounds, not optimizations, and neither is claimed to have been evaluated numerically. We now give the composition.

Fix a canonical input and put

$$
\begin{aligned}
    S&=v+e+L+1, &\qquad N&=\mu(\operatorname{saturate}(G,s)), \\
    E_{\mathrm{v}}&=\mathtt{articleEvents18}(G,s), &\qquad C_{18}&=1073741824, \\
    P&=2^{C_{18}\Psi(N)} .
  \end{aligned}
$$

Since $N\ge0$ and $\log_2(N+2)\ge0$ we have $\Psi(N)\ge0$ and $P\ge1$. Here $W$ remains reserved for the encoded input weight. All constants below are uniform in the input.

The event theorem of L13 supplies a real $B>0$ with <a name="eq-event"></a>

$$
E_{\mathrm{v}}\le B(v+1)P .
$$

This is the full search envelope: it includes the siblings required beyond a short-circuit success, and it covers initial rejection. Neither $E_{\mathrm{v}}$ nor $B$ is supplied to the program.

The closed operational derivation constructs an actual `Eval` of the fixed article body, whose charge $t$ satisfies <a name="eq-ir"></a>

$$
t\le C_0(S+100)^{170}(E_{\mathrm{v}}+1)^4 ,
$$

with $C_0=\mathtt{articleRuntimeCoefficient20}$ a fixed natural obtained from the fixed catalogue and the verified tariffs. Equation ([7](#eq-ir)) is discharged by `article_price_full_events20`; it is not postulated as a property of the input, and it includes all materialized and discarded candidates.

Initialize the physical environment $[G,s,v]$ with `initialize15` and apply the verified pointer-machine simulation to this derivation, adding the loader charge to the execution charge. The theorem `article_initialized_RAM_price20` pays using the actual encoded weight and memory bounds before substituting $W\le10(S+10)^2$, header operations and vertex scans included. Composing the input-weight bound with the degree-$30$ simulation bound gives a total charge $R$ with <a name="eq-ram"></a>

$$
R\le A_0(S+100)^{5100}(E_{\mathrm{v}}+1)^{120},\qquad
  A_0=10^{10}+(129\cdot6145^5)(C_0+\mathtt{articleRAMWidth20}+300)^{30}.
$$

Allocation, accesses, intermediate memory and fixed-code simulation have all been paid at this step; it is not a free conversion of a return value. The exponents $5100$ and $120$ are absolute.

Canonical lengths give $S\le(v+5)^2$, hence $S+100\le(v+100)^2$. From ([6](#eq-event)) and $P\ge1$,

$$
E_{\mathrm{v}}+1\le B(v+1)P+1\le(B+1)(v+100)P .
$$

All factors are nonnegative, so raising to fixed powers and substituting into ([8](#eq-ram)) yields

$$
\begin{aligned}
  R&\le A_0(v+100)^{10200}(B+1)^{120}(v+100)^{120}P^{120}\\
   &=A_0(B+1)^{120}(v+100)^{10320}\,2^{128849018880\,\Psi(N)} ,
\end{aligned}
$$

using $P^{120}=2^{120C_{18}\Psi(N)}$, $120C_{18}=128849018880$ and the degree $2\cdot5100+120=10320$. Choosing $K=(A_0+1)(B+1)^{120}>0$ proves Theorem [3](#thm:compiled). Neither $B$ nor $K$ is claimed to be numerically evaluated. This is a single absorption of overhead after the global event estimate, with fixed code and fixed degrees.

The simulation also constructs a finite `DataRuns` trace ending at a return configuration with no next `dataStep`, together with a heap root representing $\mathtt{answerVal20}(\mathtt{articleSolve18}\,G\,s)$. Soundness ensures that any returned colouring satisfies every original list and edge constraint; completeness ensures that a return exists exactly when a valid colouring does. The represented result is therefore a materialized reconstructed witness, or `none` precisely in the unsatisfiable case. The single-valued `dataStep` gives operational determinism, and source determinism identifies any two returned colourings. Halting follows from the actual finite trace, not merely from uniqueness of a return value. Theorem [1](#thm:main) follows from Theorem [3](#thm:compiled) by absorbing the constants into the $O(\cdot)$ and applying the representation discussion of Section [2](#sec:prelim).

### Input encodings

For the three preserved input codecs, `C65InputBounds20` proves weight at most $10(S+10)^2$ and bit length at most $30(S+10)^2$. Under canonical length bounds these become $20(v+5)^3$ and $60(v+5)^3$, and the explicit ordinary input length is at most $100(v+5)^3$. The controller tuple $[v,G,s]$, the environment $[G,s,v]$ and the `wire15` input are *different* encodings: equality of their weight bounds does not make them equal values, and the development does not treat them as interchangeable. Initialization is executed and paid.

<a name="sec:gain"></a>

## The extension C65-G

This section generalizes the upper-bound argument to arbitrary binary forbidden-pair constraints. It is *not* a smaller exponent in $\Psi$: the weight coefficient is identical to that of Theorem [3](#thm:compiled), and only the polynomial degree differs. Its main runtime theorem is part of the dependency closure audited in Section [13](#sec:lean).

Consider a finite binary CSP over $D$ with lists $L_v$ and forbidden pairs $F_{uv}\subseteq D\times D$, transposed under reversal, unary forbidden values being absorbed into the lists. Define the *strong shadow* $G$ by including an edge $uv$ exactly when $F_{uv}$ contains the graph of some bijection $g_{uv}:D\to D$. If this simple shadow has diameter at most three, the bound of Theorem [1](#thm:main) holds for decision and witness reconstruction. Arbitrary extra binary forbidden pairs may coexist with strong edges. The matching test uses the full domain $D$, not the current sublists. For each shadow edge fix a preferred such bijection with $g_{vu}=g_{uv}^{-1}$; products of these bijections around cycles are *not* required to be the identity, so the constraints may be arbitrarily frustrated and no global palette renaming is assumed.

<div class="lemL">

**Lemma 15** (G01 — Strong shadow and propagation). *A strong edge $uv$ contains the three forbidden pairs $(a,g_{uv}(a))$ for a permutation $g_{uv}\in S_3$. A forbidden table may contain more than one permutation or extra cells; keep every forbidden pair, not merely the selected permutation. Strong shadow membership is tested by enumerating six permutations, and the diameter by breadth-first search. A single forbidden cell or a partial matching does not count as a strong edge unless the full table contains a complete matching. Singleton propagation removes *every* value forbidden jointly with the pinned value at its neighbours; it is sound and monotone. In a closed state a singleton adjacent by a strong edge cannot have a ternary neighbour. When all lists have size at most two, L01 applies directly to the full forbidden tables. Unary constraints and self-relations are normalized by deleting precisely the forbidden diagonal values.*

</div>

**Lean (partial).** `Gain.completePermutations_exact`, `.closed_no_singleton_ternary`, `.normalizeLoops_models` (`C65Gain17`); `Gain.close_spec` (`C65GainClosure17`); `Gain.reduceGain_equisat` (`C65GainTerminal17`). *Missing clause:* no certified breadth-first diameter check was identified in this closure; the diameter is a hypothesis of the main theorem rather than something the program verifies. The reference to SCC inherited from L01 is also uncertified.

<div class="lemL">

**Lemma 16** (G02 — Transport along a simple path). *For a path $x_0,\dots,x_t$ pick bijections $f_i:D\to D$ recursively with $f_0=\mathrm{id}$ and $f_{i+1}=g_{x_ix_{i+1}}f_i$, composition acting right to left. If the actual colours are $c_i=f_i(z_i)$, the preferred edge prohibition becomes $z_{i+1}\ne z_i$, and the transported list is $f_i^{-1}(L_i)$. Because the path is simple there is no conflicting definition within it, and no equality of coordinate choices across different paths is required. Every conclusion is translated back to the actual palette of the pivot and target before counting, and extra constraints, which only restrict extensions, are kept in the actual state. Hence the B2/B3 propagation of L04 holds for paths of strong edges without any global balance hypothesis.*

</div>

**Lean (partial).** `Gain.local_path_transport` (`C65Gain17`); `Gain.transportedList_mem`, `.transportedList_card`, `.strong_binary_path2_pin`, `.strong_binary_path3_pin` (`C65GainPaths17`). *Missing clause:* local edge transport and the complete proofs for the lengths two and three actually used by B2/B3 are formalised, but no generic gauge statement for a simple path of arbitrary length $t$, with the full recursive construction of the $f_i$, was identified.

<div class="lemL">

**Lemma 17** (G03 — Quotient under a functional correspondence). *A branch requiring $c_y=h(c_x)$ with $h\in S_3$ can be contracted. In an identified class represent each original vertex $i$ by a bijection $f_i$ from the representative’s colour to the original colour, and intersect the transported lists $f_i^{-1}(L_i)$. For every internal forbidden table test the three representative values and remove those violating a constraint; for external constraints transport both endpoints by inverse maps and union parallel forbidden tables, retaining all cells. A preferred strong edge $uv$ transports to the permutation $f_v^{-1}g_{uv}f_u$ when its endpoints remain distinct. An internal gain loop $g$ prohibits the fixed points of $g$ in representative coordinates, and must not be discarded before this check. This gives a bijection between the solutions of the guarded branch and of the quotient, with a reconstruction map. The strong shadow of the quotient retains the image of each external old strong edge, hence has diameter no larger than before; if two ternaries are identified the measure drops by at least one; lists of unaffected owners cannot grow; and all tables have at most nine entries per ordered pair, so sizes stay polynomial.*

</div>

**Lean.** `Gain.guardedSolutionEquiv`, `.internal_constraint_kept`, `.parallel_constraint_kept`, `.quotient_strong_image`, `.quotient_shadow_diameter`, `.quotient_two_ternaries_drop` (`C65GainQuotient17`).

<div class="lemL">

**Lemma 18** (G04 — Corrected B4 with gains). *For distinct ternaries $x,y$ and any common strong neighbour $a$ put $h_a=g_{ya}^{-1}g_{xa}$, and partition the common neighbours into the at most six classes $A_h=\{a:h_a=h\}$. Put $U_h=T\cap N_G(A_h)$, where $G$ is now the strong shadow. If some $|U_h|\ge E$, branch on $c_y=h(c_x)$, contracting via G03, and on the six pairs $(s,t)$ with $t\ne h(s)$. In those six branches $g_{xa}(s)\ne g_{ya}(t)$ for every $a\in A_h$, so each such common neighbour loses two distinct values and is a singleton or contradictory; every ternary in $U_h$ then loses a value, or has already lost ternary status, giving loss at least $E$. The correspondence branch loses at least one, and any immediately impossible alternative is rejected with a valid certificate.*

**Crucial difference from ordinary B4.* Even when $xy$ is an edge, $h$ need not be the preferred edge gain, so a branch $c_y=h(c_x)$ may survive. The threshold $E$ must therefore be used for *every* pair, adjacent pairs included, rather than the smaller all-long threshold $\Delta$ of L05. In a quiet state the union over $h$ has size less than $6E$.*

</div>

**Lean.** `Gain.Phase18.Eligible18` (`C65GainSelection18`); `Gain.correspondence_branch_cover` (`C65GainBranch17`); `Gain.twoChild_gain_b4_progress` (`C65GainClosure17`); `Gain.Phase18.b4_gain_budget18` (`C65GainB4Budget18`). The two conventions coexist in the sources: `Preliminary18.Eligible18` selects $\Delta$ or $E$ by adjacency, while `Gain.Phase18.Eligible18` uses $E$ per class for every pair. The generalized rule does not replace the ordinary one, which has its own proof of the sharper threshold.

<div class="lemL">

**Lemma 19** (G05 — Transport of the complete weighted argument). *B1 holds because a pin removes a value from every ternary strong neighbour; B2 and B3 hold by G02; B4 is G04. Use the strong shadow for *all* geometric counts in L06, the ambient diameter included. The quiet-state bound for common-neighbour unions becomes $6E$ instead of $E$, so the source-role load in L08 is at most $6E$ instead of $E$, the destination-role bound remaining $\Delta$. The second moment, the trimming and the choice of a single sample remain valid after adjusting absolute constants. Marking a route through a strong neighbour makes its first interior binary or contradictory, and the live-route migration of L10 is unchanged by G02. Count distinct endpoints and targets in the shadow, never individual gain labels; freeze the shadow within a phase and keep every extra constraint active. The phase count L12 is unchanged, and the recurrence L13 pays B4-G as one short child plus at most six long children, even for adjacent pairs, the loss $E$ or a fixed fraction of it being enough, while B1 still uses $\Delta$.*

</div>

**Lean (partial).** `Gain.gain_quiet_b4_count`, `.gain_selected_abundance` (`C65GainBridge17`); `Gain.Phase18.gain_macro_concrete_subexponential18` (`C65GainConcrete18`); `Gain.Phase18.b4_gain_budget18` (`C65GainB4Budget18`). *Certification scope.* Priced RAM: formally verified in Lean. Binary simulation: conventional mathematical proof. Full binary Lean certification: pending. See Appendix [A](#sec:binary-appendix).

The generalized runtime theorem is itself part of the audited package:

    theorem Gain.c65g_time_bound :
      exists K : Real, 0 < K and forall {n} (s : Gain.Physical19.Flat19 n),
        Gain.Control21.CanonicalFlat21 s ->
        DiameterAtMostThree (Gain.strongShadow (Gain.Physical19.decode19 s)) ->
        exists ticks, Gain.Control21.GainArticleRAMExecution21 s ticks and
          (ticks : Real) <= K * (n + 100) ^ 5220 *
            weight 128849018880 (Gain.Solver18.articleMeasure18 (decode19 s)) and
          (soundness w.r.t. Gain.Models) and (completeness, as an iff) and
          (determinism of the answer and of dataStep)

Its hypothesis is exactly the strong-shadow condition stated at the head of this section, its measure is the ternary count of the decoded instance after initial closure, and its weight coefficient is the same $128849018880$ as Theorem [3](#thm:compiled). The polynomial degree is $5220$, smaller than the $10320$ of the direct ordinary proof.

**Lean.** `Gain.c65g_time_bound` (`C65GainTimeBound21`).

<div class="lemL">

**Lemma 20** (G06 — Ordinary colouring as a specialization). *For ordinary graph list colouring set $F_{uv}=\{(c,c):c\in D\}$ on each edge and $\emptyset$ on each nonedge. Every edge then carries the identity matching and the strong shadow is exactly the original graph; the lists, solutions, initial measure and witness map agree. Thus C65-G implies the ordinary statement, while ordinary B4 may still use its sharper adjacent threshold as an optional specialization. The more general theorem does *not* imply a bound for arbitrary diameter-three CSPs in which “edges” may carry only empty or partial forbidden matchings: adding empty constraints could make any graph appear to have diameter one without enabling a single useful propagation.*

</div>

**Lean (partial).** `Gain.identity_strong`, `.ordinary_models`, `.ordinary_shadow` (`C65Gain17`); `Gain.encodedState_measure` (`C65GainBridge17`). *Certification scope.* Priced RAM: formally verified in Lean. Binary simulation: conventional mathematical proof. Full binary Lean certification: pending. See Appendix [A](#sec:binary-appendix).

The specialization is also operational in the audited package. The theorem `c65_identity_time_bound22` states, for an ordinary `EGraph` and `State` under the canonical bounds $|s|\le3n$ and $|E|\le n^2$ and diameter at most three, that the program `Identity22.solve22` — which routes the ordinary problem *through* the generalized machinery — halts within

$$
K(n+100)^{5220}\,2^{128849018880\,\Psi(N)}
$$

and is sound, complete and deterministic with respect to the same `Valid G.graph (sem s)` of Section [2](#sec:prelim). The ordinary bound therefore has two formal derivations in this package: the direct one of Theorem [3](#thm:compiled), of degree $10320$, and this one through C65-G, of degree $5220$. They are not independent confirmations: $463$ of the $468$ modules behind the direct theorem also lie in the dependency closure of this one, including the shared definitions, analysis and machine model.

**Lean.** `c65_identity_time_bound22` (`C65IdentityTimeBound22`); `transformed_measure22` (`C65IdentitySemantics22`); `Identity22.solve22`, `Identity22.program22`, `Identity22.RAMExecution22`.

<a name="sec:lean"></a>

## Formal verification

### The development

The development is written in Lean 4.19.0 \[[8](#bib-lean4)\] against Mathlib \[[7](#bib-mathlib)\] at the pinned commit recorded in `lake-manifest.json`, together with eight further pinned dependencies. The union of the dependency closures of the three runtime theorems proved here comprises $598$ of our own modules and $6567$ theorems whose names are neither private nor compiler-internal. The first main statement is

    theorem c65_time_bound :
      exists K : Real, 0 < K and forall (p : Problem18), Canonical19 p ->
        DiameterAtMostThree (simpleOf p.graph) ->
        exists ticks : Nat, ArticleRAMExecution20 p.graph p.state ticks and
          (ticks : Real) <= K * (p.vertices + 100) ^ 10320 *
            weight 128849018880 (articleMeasure18 p.graph p.state) and
          (forall f, articleSolve18 p.graph p.state = some f ->
             Valid p.graph.graph (sem p.state) f) and
          ((exists f, articleSolve18 p.graph p.state = some f) <->
             (exists f, Valid p.graph.graph (sem p.state) f)) and
          (forall f g, ... -> f = g) and (forall cfg x y, ... -> x = y)

where `ArticleRAMExecution20` asserts a paid input allocation, an actual halting run of a fixed first-order program on the tariffed RAM of Section [10](#sec:model), and a heap representation of the answer. It is an operational execution statement, not a bound on an assumed execution.

### Coverage of the lemmas

Of the twenty lemmas above, fourteen are formalised and six are formalised only in part in Lean, as marked in place. The certified runtimes for ordinary C65, C65-G and the identity specialization are all in the priced RAM model of Section [10](#sec:model). The remaining Lean obligations concern the SCC implementation in L01, Python equivalence in L14, a diameter check in G01, the arbitrary-length gauge in G02, and full binary certification for L14, G05 and G06. Appendix [A](#sec:binary-appendix) closes the conventional binary cost transfer for these three runtime theorems on their respective promised inputs.

### Proof holes and axioms

The development contains no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `implemented_by` or `extern`, and no kernel-bypass directive. The verification script rejects these tokens in all source modules, except `opaque`, whose absence was checked by a separate text search. Uses of `decide` are ordinary kernel-checked decisions on finite instances.

Running `#print axioms` on each of these $6567$ theorems gives:

<div class="center">

| Theorems | Axioms used                                 |
|---------:|:--------------------------------------------|
|   $2688$ | `propext`, `Classical.choice`, `Quot.sound` |
|   $1514$ | none                                        |
|   $1317$ | `propext`, `Quot.sound`                     |
|   $1042$ | `propext`                                   |
|      $6$ | `Quot.sound`                                |
|   $6567$ | total                                       |

</div>

These three are exactly the axioms Mathlib itself relies on; there is no project-specific axiom. In particular `c65_time_bound`, `Gain.c65g_time_bound` and `c65_identity_time_bound22` each depend on `propext`, `Classical.choice` and `Quot.sound`, and on nothing further. Private and compiler-internal names are not queried individually, but the query is transitive, so they are covered wherever an audited theorem depends on them.

### Reproduction

From the package root, with the pinned toolchain and dependency revisions available, run

    python3 scripts/verify_integrity.py
    lake exe cache get
    python3 scripts/verify.py

The verifier checks the toolchain version and the nine dependency commits, re-hashes every source module against the manifest, rejects the forbidden tokens, builds the three main targets, prints their literal statements, and runs the per-theorem axiom query, requiring exact name coverage against the expected set and rejecting any axiom outside the three above. Full command output is written to `verification/generated/`.

The full verifier has been run by continuous integration on Ubuntu 24.04, from a clean clone with no build cache of our own, and passed. The run and the commit it covers are recorded in `verification/PUBLICATION_SCOPE.json`.

<a name="sec:limits"></a>

## Limitations

We state the boundaries of the claim explicitly.

1.  **Cost model.** Theorem [3](#thm:compiled) is kernel-checked for the tariffed RAM of Section [10](#sec:model). The deterministic multitape transfer in Appendix [A](#sec:binary-appendix) is a conventional mathematical proof. Full binary Lean certification, native compiler certification and wall-clock performance claims remain outside the result.

2.  **The logarithm remains.** We do not prove a $2^{O(\sqrt N)}$ bound, nor $2^{O(N^\alpha)}$ for any $\alpha<1/2$, and the obstruction is structural rather than an artefact of loose accounting. The quiet-state count of L06 requires $\Delta E=O(m/C^2)$; the trimming of L09 requires $E,\Delta=O(mp)$; and the branch-position cost of L12 includes $(m/q)\log_2(m+2)$. Merely reducing $q$, or counting positions by binomial coefficients instead, does not establish a stronger general bound: by ([5](#eq-balance)) the two terms are already balanced at $q=\Theta(\Psi(m))$.

3.  **Constants.** The degree $10320$ and the coefficient $128849018880$ are sufficient proof constants, never evaluated or tuned. They say nothing about practical running time, and the algorithm as specified should not be expected to be practical.

4.  **P versus NP.** Nothing here bears on it. This is a worst-case upper bound for one parameterised problem. (Earlier revisions of the development used the namespace `PNPLean` for historical reasons; it has been renamed.)

5.  **Originality.** We make no claim of scientific priority. The comparison in Section 1 rests on a finite and terminology-sensitive literature search, and we would be glad to be corrected.

6.  **Reference implementation.** A Python reference implementation exists but is *not* proved equivalent to the formalised program. The verified object is the Lean program alone.

7.  **The generalized variant.** The runtime theorem for C65-G is machine-checked under its stated hypotheses. Lemmas G01, G02, G05 and G06 as written in Section [12](#sec:gain) remain formalised only in part in Lean. The conventional binary cost transfers for G05 and G06 are proved in Appendix [A](#sec:binary-appendix). In particular the diameter of the strong shadow is a hypothesis, not something the program checks.

8.  **The status of ETH.** The lower bound quoted in Section 1 is conditional on ETH, which was challenged in October 2026 by claimed $2^{o(n)}$ algorithms for 3-SAT; those claims were unreviewed at the time of writing. The Satisfiability Hypothesis discussed in \[[6](#bib-SH26)\] would support a comparable bound.

9.  **Peer review.** This work has not been peer reviewed. The Lean sources were developed with AI assistance and checked by the Lean kernel; kernel acceptance speaks to the proofs, not to the adequacy of the definitions, for which see Section [2](#sec:prelim).

<a name="sec:binary-appendix"></a>

## Conventional binary multitape simulation

The symbol $L$ in this appendix denotes the length of the encoded input in bits.

Companion appendix for ordinary C65, C65-G, and the ordinary identity specialization. Public RAM source revision `9018388031c8be726195937ab9dfe7c0681d4da1`. Binary extension reference `17c736ee49f3aac0f32944ed48cfb0057746f919`.

### Statement and computational model

**Theorem.** On the promised inputs specified below, each of the three published priced-RAM executions admits a deterministic multitape Turing-machine implementation that decides the same instance and writes the same reconstructed colouring. Let $v$ be the number of vertices, $L$ the input bit length, and $T$ the total certified RAM tariff, including the initialization tariff. A single constant $A>0$ suffices for the three fixed programs, with binary running time

$$
B\le A(T+L+1)^3.
$$

Here time counts elementary tape transitions. The machine requires neither $T$ nor an upper bound on the number of transitions as input. This is a conventional mathematical theorem about an explicitly described simulator. The universal Lean refinement for the Round 26 controller remains open.

Fix one program and its entry expression throughout a simulation. An instruction on a multitape Turing machine sees one symbol on each of a fixed number of tapes, modifies these symbols, moves each head by at most one, and changes a finite control state. We first describe work tapes with a fixed finite alphabet containing bit symbols and boundary markers. To obtain binary work tapes, encode each work symbol, including logical blank, by a fixed-length binary block. Physical unused cells are initially blank. On the first visit to an unwritten block, its blanks represent logical blank. A transition reads and rewrites a bounded number of blocks and advances each head by at most one block. Storing the symbols of these blocks in finite control and tracking the block position gives a constant number of elementary bit-tape transitions per work-alphabet transition. The separate input and output tapes carry the stated bit strings directly, with the physical blank marking the end of input. Scans in this appendix refer to monotone head moves to marked boundaries and back. Copying or clearing a region of $w$ symbols takes $O(w+1)$ moves, with a separate tape when a copy is needed.

### Lemma 1. Input and exact initialization

Let $\beta(a)$ be the least-significant-bit-first binary word of a natural number $a$, without redundant high zeroes. Use the empty word for zero and put $b(a)=|\beta(a)|$. Frame a bit word $d_1\cdots d_k$ by $1d_1\cdots 1d_k0$. The value grammar, which agrees with `BinaryInput16.valueBits` on the unexpanded values, is

$$
\begin{aligned}
C(\mathrm{nil})&=00,\\
C(\mathrm{nat}(a))&=01\,\mathrm{frame}(\beta(a)),\\
C(\mathrm{pair}(x,y))&=1\,C(x)C(y).
\end{aligned}
$$

The leading tag chooses the constructor. On an atom, every marker $1$ consumes one additional payload bit and the first unpaired $0$ ends the word. This grammar determines a unique parse. Reject malformed encodings, including a nonempty natural word with redundant high zeroes or additional bits after the root. A list is a right spine of pair constructors ending in nil. A record $(a,b)$ is a pair of two natural atoms.

The ordinary and identity inputs have the fields

$$
[\mathrm{edgesVal}(G),\mathrm{stateVal}(s),\mathrm{nat}(v)].
$$

The first field contains the stored ordered edge records, with endpoint labels in $0,\ldots,v-1$. The second contains allowed vertex-colour pairs, with colour in $\{0,1,2\}$. The generalized input has fields in this order

$$
[\mathrm{nat}(v),\mathrm{stateVal}(s.\mathrm{domains}),\mathrm{pairsVal}(s.\mathrm{tables})].
$$

A forbidden pair between vertex-colour atoms $(u,a)$ and $(w,b)$ is stored as the key pair $(3u+a,3w+b)$. Keep every physical row in its original order, including repetitions, loops in generalized tables, and any permitted inert keys. This encoding is canonical for the given physical lists and number, including their order and multiplicities. Reordering or deduplicating would change the physical input whose tariff is certified.

The ordinary and identity theorems assume at most $v^2$ stored edge rows and $3v$ domain rows, and diameter at most three in the ordinary graph. The graph representation provides symmetry and irreflexivity. The generalized theorem assumes at most $3v$ domain rows and $9v^2$ table rows, table keys at most $3v+3$, transpose symmetry for the decoded valid keys, and diameter at most three in the strong shadow. The encoding accepts the whole permitted numeric key range. Only the keys of the form $3u+a$ for valid vertices and colours are consulted by the decoded forbidden relation. These are promises in the complexity theorem. The parser verifies the bit grammar and constructs the stored data. It does not test diameter, impose an ordering or eliminate duplicates. Inputs outside the promises carry no claim of solver correctness or time in this appendix.

If the two lists contain $r_1,r_2$ rows, each row contributing its two attributes $a,b$, the exact bit count is

$$
L=12+2b(v)+8(r_1+r_2)+2\sum_{\text{stored rows }(a,b)}(b(a)+b(b)),
$$

where the sum counts each occurrence. The outer spine has three pair tags and one nil. Each row contributes its spine tag, its record pair tag and its two atom tags and delimiters. The bit lengths of all attributes are $O(\log_2(v+2))$ under the promises, so $L=O((v+1)^2\log_2(v+2))$.

For $v\in\{0,1\}$, the inequality $v\le L+1$ holds trivially. For $v\ge2$, the diameter promise guarantees a walk between every pair of vertices in the relevant graph, hence connectivity. A spanning tree therefore contains $v-1$ distinct edges. In the ordinary graph each edge is witnessed by a stored edge row. In the generalized case a strong-shadow edge from $u$ to $w$ has a permutation $g$ with $(a,g(a))$ forbidden for every colour $a$. Taking $a=0$ gives a stored row $(3u,3w+g(0))$ by `decode_table19`. Each row witnesses at most one unordered edge because its vertex endpoints are determined by its keys. Thus the spanning-tree edges require at least $v-1$ distinct rows. Each row uses at least one input bit, so $v-1\le L$ and hence $v\le L+1$. The lower bound uses the diameter promise and needs no padding. A sparse word outside the promise can encode a large isolated vertex universe using only the bits of $v$.

Initialize an empty heap with a current cell count of zero. Store a stack of unfinished pair nodes. On a pair tag push a marker requesting its left child. A completed left child replaces this marker by its binary address and a marker requesting the right child. A completed right child pops this frame, appends the pair of the two references, and reports the new address as the completed value. At an atom, append its literal payload as one cell and report the new address. At nil, report address zero and allocate nothing. Completion at an empty parsing stack yields the root. Allocation uses address one plus the old cell count. Induction on the parsed constructor shows that the order of heap cells and the root are exactly those of `initialize15`: in a pair, the left subtree is built first, then the right subtree, then the pair itself. Install mode `eval` with this root, the fixed entry label and an empty continuation stack. Retain the vertex count in the input data or copy the corresponding atom to a work tape by a constant number of heap projections before evaluation.

There are $O(L+1)$ parsing events, counting consumed bits, updates of markers, completed nodes and pair returns. Each constructor is encountered once and causes only a bounded number of these updates. During this phase there are at most $L$ cells and $L$ unfinished frames. Binary words supplied by the input, addresses and counters have $O(L+1)$ bits each, giving a generous $O((L+1)^2)$ bound on the stored regions. Each event takes at most a fixed number of sweeps over such regions, using separate tapes for the current payload, saved address or allocation count. Thus the initialization and any extraction of $v$ at this stage cost $O((L+1)^3)$. If the vertex field is recovered from the initial heap, a fixed number of lookups suffice. Each visits at most $L$ records, comparing binary addresses of length at most $O(L+1)$, so this also fits the initialization bound. All tree traversal here is on the explicit input word.

### Lemma 2. Configuration representation and prefix bounds

The heap is a sequence of tagged records in increasing allocation order. Address zero denotes nil outside the heap. An atom stores a framed binary natural. A pair stores two independently framed binary addresses. The $j$-th record has address $j$. There is no copying of the records pointed to by a pair. Code is finite: assign fixed identifiers to the entry, procedure bodies, subexpressions, argument-list tails, procedure labels and binary opcodes that appear in the fixed program. A call table selects the first matching label, as `lookup` does. The remaining tapes store the mode tag, its reference and code fields, and the stack from top to bottom as tagged records. Stack records include the fixed identifiers and references carried by their constructors. Registers used for tape routines contain only bits, finite tags, copied fields, binary counters and arithmetic scratch. The simulated modes are `eval`, `args`, `retArgs` and `ret`. No continuation is an unbounded code object on tape.

Write $I$ for the initialization charge, $t$ for the successful-step charge of an arbitrary prefix after initialization, and $H$ for its heap. The published execution satisfies $I+t\le T$. The RAM heap size `bits H` is one plus the sum over its cells of $b(a)+3$ for an atom and $b(p)+b(q)+3$ for a pair. Each allocation appends precisely one cell, and its tariff includes at least that cell’s size. Nil initialization leaves the heap unchanged. Induction on the input constructors gives $\mathrm{bits}(H_0)\le 1+I$. At any successful raw transition, an allocation increases this heap measure by at most the raw tariff, and a nonallocating transition leaves it unchanged. Thus

$$
\mathrm{bits}(H)\le1+I+t
$$

for every prefix. This uses the initialization inequality and the priced-transition growth inequality. They also bound the number of heap cells. Framing doubles each natural payload and adds a constant number of symbols per field and per cell. Therefore the actual heap tape length is $O(I+t+1)$.

The `saveCost` charged by every successful step includes both the successor mode size and the full successor stack size. In those measures, the variable fields contribute their binary lengths, with a fixed overhead per constructor and the code-width summands. For our fixed code, the binary identifiers use only a fixed number of symbols. All other fields use the framing above. The actual mode and stack tape lengths are bounded by a constant times the respective size measures. At a noninitial boundary their sum is therefore $O(t+1)$. The initial stack is empty, and its initial mode root is at most the number of initialized cells. The initial mode needs only $O(I+L+1)$ bits. The fixed dictionary suffices at every reachable boundary because each installed expression is the entry, a child subexpression, a static argument tail, or a first-match procedure body. An induction on the transition rules preserves this property. Heap references in pairs are to previously allocated cells, including zero. The same induction preserves validity of live references since a read returns an existing field and all allocations use existing references or literal atoms. This is the compact pointer representation whose construction from source evaluation is verified by `eval_pointer_execution`. The bound used here applies to prefixes, including the stack at each prefix.

Set $S=T+L+1$. A complete stored configuration has length $O(S)$ at each certified boundary. The retained input or vertex field costs at most $O(L+1)$. Below, every work operation also uses at most $O(S)$ space after initialization, including temporary arithmetic words and a fixed number of copies of tape regions. Neither the simulator nor its parser allocates a tape region of size $T$ in advance.

### Lemma 3. Local simulation of the machine

Use separate tapes for the heap, continuation, mode fields and a fixed number of scratch words, such as a target address, ordinal, operands, result and work copies. Each routine starts and ends with heads at marked origins. The constant dictionary is implemented by finite control reading a fixed-length identifier. Its runtime use does not evaluate a procedure as one tape instruction.

### Heap and control operations

To read a positive address, scan the heap in order with a binary ordinal on a separate tape, starting at one. For each record, compare the ordinal and the retained target by scanning their binary words and resetting their heads. Increment the ordinal with a carry scan. On a match, copy the tag and fields. At the end marker without a match return absence. A request for address zero gives absence immediately. The heap head moves forward between records and is rewound once after the lookup. There are $O(S)$ records and each comparison, counter update, field copy and local head reset takes at most $O(S)$ moves. This costs $O(S^2)$ per lookup, including unsuccessful lookups. Allocation scans to the end, appends one record, and returns the new ordinal. Counting existing records to derive this ordinal costs at most $O(S^2)$. Old addresses are unchanged.

To read variable $i$, follow the second field of each of the first $i$ list pairs and return the first field at the next pair. An absent or nonpair cell fails. This realizes `readList` with at most $i+1$ heap visits. The maximum variable index in the finite code is an absolute machine constant. Stack operations read or write a bounded number of fields and preserve the remaining stack. One implementation copies the affected records and untouched suffix to a different tape in one sweep and exchanges the roles of the tapes in finite control. Stack moves, register installation and full mode/stack copies therefore cost $O(S)$ per transition. There is no unbounded tape-level object hidden in a register.

### Exact binary arithmetic

Let $w$ be one plus the largest payload length of the operands. The operands are heap atoms, so $w=O(S)$. Copying, reversing and aligning marked words takes $O(w)$ moves by traversing separate tapes. Each result is normalized by removing redundant high zeroes, with an empty word for zero. Test equality and order by comparing word lengths and then comparing from the high end when lengths agree. These comparisons produce the natural numbers zero or one. Addition scans from the low end with a one-bit carry. Subtraction first compares and returns zero if the minuend is smaller. Otherwise a low-to-high borrow scan gives the exact difference. These operations use a constant number of passes, including head resets.

For multiplication, scan the bits of one operand once on a separate tape, maintain a shifted copy of the other operand and keep a running sum. On a one bit add the shifted copy, then shift by one place for the next round. After $j$ low bits the sum equals the other operand times the integer specified by those $j$ bits. The current shift and addition establish the invariant at $j+1$. The intermediate words have length at most $2w+O(1)$. There are at most $w$ rounds with a constant number of scans and rewinds over $O(w)$ cells per round. The multiplier reader head can remain at the next bit while the other heads make these passes.

For a positive divisor $d$, read the dividend from the high end. Maintain the remainder $0\le r<d$ of the processed prefix. On the next bit $b$ form $z=2r+b$. If $z\ge d$, emit quotient bit one on a scratch tape and set $r$ to $z-d$. Otherwise emit zero and set $r$ to $z$. Since $0\le z<2d$, one comparison and at most one subtraction suffice. If the old prefix is $qd+r$, the new prefix is $(2q)d+z$, and the quotient bit and remainder just described give its quotient and remainder by $d$. All words, including the shifted remainder, have $O(w)$ bits. The quotient can be reversed and normalized in a final linear pass. There are at most $w$ rounds of $O(w)$ moves. For $d=0$, return quotient zero and remainder equal to the dividend, the Lean conventions. Select the appropriate word for division or modulo. Thus every scalar operation takes $O(w^2)$ moves or less and uses only $O(w)$ scratch symbols. All word operations above are actual sequential scans, with shifts implemented by copying or alignment, rather than constant-time word primitives.

### Exhaustive dispatch

The following groups cover each case of `HeapControlMachine14.rawStep`, including the alternatives with no successor.

- **Mode eval.** For `var`, perform the environment lookup and return its address. For `lit`, allocate the literal atom and return its address. For `nil`, return address zero. For `pair`, push `pairLeft` with right code and environment and evaluate the left code. For `fst`, `snd` or `isnil`, push the corresponding tag and evaluate the operand. For `bin`, push `binLeft` with opcode, right code and environment and evaluate the left operand. For `ite`, push the two branch identifiers and environment and evaluate the condition. For `letE`, save the body and environment and evaluate the bound expression. For `call`, push its label and enter `args` with the current environment and the static argument-list identifier.

- **Mode args.** The empty list returns address zero in `retArgs`. Otherwise push `argsHead` with the argument tail identifier and environment, and evaluate the head.

- **Mode retArgs.** With `argsTail`, pop it, allocate the pair of its saved head and the returned tail, and return the new address in `retArgs`. With `call`, choose the first matching body, pop the frame and enter that body with the constructed argument list as environment. A missing body or inappropriate frame, including empty stack, fails in this mode.

- **Mode ret, pair and inspection frames.** With `pairLeft`, replace it by `pairRight` with the first reference, then evaluate the saved right expression in the saved environment. With `pairRight`, pop it, allocate the pair of saved head and current result, and return its address. With `fst` or `snd`, require a pair at the current reference, pop the frame and return its specified field. With `isnil`, pop the frame and allocate atom one if the reference is zero and atom zero otherwise. A null reference differs from the reference to an allocated atom zero.

- **Mode ret, arithmetic and binding frames.** With `binLeft`, replace it by `binRight` with the opcode and the first reference, then evaluate the saved right expression in the saved environment. With `binRight`, require two atoms at the stored and returned references, perform the indicated operation and allocate its result, pop the frame and return the new reference. With `ite`, require an atom, pop the frame and restore the saved environment, selecting the no-code for zero and yes-code for nonzero. With `letE`, allocate the pair of the returned reference and saved environment, pop the frame and enter the body in this extended environment.

- **Mode ret, arguments and termination.** With `argsHead`, install `argsTail` holding the returned head and resume `args` with the saved continuation list and environment. With no frame, stop evaluation and run the output routine. Any other top tag, or any wrong or absent cell required by these rules, is an operational fault rather than a legitimate answer.

On each successful case these operations give the exact successor heap, mode and continuation, including argument evaluation order and the order of physical allocations. In the priced `step` the successor is unchanged and `saveCost` is added to the raw cost. The tariff is an observer and plays no role in choosing the transition. The same erasure is formalized by `dataStep_exact` and `erase_run`. By induction on the certified trace the simulator reaches the corresponding representation after each transition. No operational fault is encountered: every nonterminal boundary in the trace has a successor and the final boundary is explicitly `ret` with empty stack. The two types of absence of a successor remain distinct in the simulator.

Each transition uses a fixed number of heap visits or allocations, apart from the statically bounded variable lookup. There are only a fixed number of whole-region copies, and at most one scalar operation. Thus each simulated transition and the final dispatch check take at most $C_P S^2$ moves, with $C_P$ depending only on the fixed program and tape routines. Scratch fields, including new arithmetic results and addresses, have $O(S)$ bits. Each separate tape contains at most a fixed number of such objects in addition to the representation already bounded at the previous and next boundaries.

### Lemma 4. Output by reference

The ordinary theorem returns a heap reference representing `answerVal20 (articleSolve18 G s)`. The generalized theorem uses `answerVal21 (articleSolve18 (decode19 s))` in its own namespace. The identity theorem uses `answerVal21 (solve22 G s)`. Both answer-value functions return nil when no colouring is found. On success they return a pair whose first field is the value `colorWords20 (coloringWords20 f)` and whose second field is nil. The inner value is a list of natural atoms in the order of `List.finRange v`. The wrapper and the list spine consist of pairs, while the colours are atoms. The certified algorithm has already reconstructed the colouring at the original vertex indices.

If the returned reference is zero, write the bit $0$. Otherwise read the wrapper, require a pair with right reference zero and write $1$. For each of the $v$ vertices, read the pair at the current spine reference, then the atom at its first field. For colour $a\in\{0,1,2\}$ write $[a=1,a=2]$ and continue at the right field. Check that the list terminates at zero. After $j$ iterations the current reference represents the suffix starting at vertex $j$, and the output contains exactly the encodings for the first $j$ vertices. This follows by induction from the actual heap reads required by the inductive relation `Represents`. A valid empty success has an allocated wrapper with both fields zero, and its output is $1$. The rejected case at root zero emits $0$. A malformed output is a separate fault and is excluded by the certified final representation.

A successful output has $2v+1$ bits. There are at most $2v+1$ heap reads and $O(v+1)$ counter updates and written bits. Since $v\le L+1$, this costs $O((v+1)S^2)\subseteq O(S^3)$. Only the wrapper, the list spine and the individual colour atoms are read, so no general traversal or unfolding of the heap DAG is needed. The semantic traversal is the one characterized by `Round23IO.readAnswer`. The proof here realizes that traversal on physical tapes and charges its cost.

### Lemma 5. Global composition

Let $R$ be the number of successful priced steps in the certified trace. Each successful step includes at least the unit term of `saveCost`, so $R\le T$. By Lemma 1 the simulator starts in the exact encoded initial configuration. Lemma 3 preserves the representation at each of the $R$ boundaries, by induction on that trace. At the empty-stack return, Lemma 4 writes the specified binary answer and the machine halts. The construction is deterministic at the tape level as each phase uses a deterministic local rule and each called body is selected by first match. The Lean soundness, completeness and reconstruction statements therefore apply to its output. The total number of moves, including setup and the transition into the halting state, satisfies

$$
B\le C_0(L+1)^3+C_1(R+1)S^2+C_2(v+1)S^2\le A S^3.
$$

The constants in the first inequality are from the grammar, the fixed tape operations, program dictionaries, maximum static argument index and output convention. The second inequality uses $R+1\le S$ and $v+1\le L+2\le 2S$. Take the largest resulting constant for the three fixed programs and include the fixed alphabet-to-bits overhead. This yields an absolute $A$, with no dependence on the input or recursion. The reduction simulates a single global RAM trace. Work for recursive calls is already in its tariff, so no independent polynomial factor is multiplied at each recursion level.

### Applications to C65, C65-G and identity

Write

$$
\Psi(N)=\sqrt{N\log_2(N+2)},\qquad E=128849018880 .
$$

This is the function used by the certified `weight`. The ordinary measure is `mu (saturate G s)`. The generalized measure is the cardinality of the ternary set after `close` on the decoded instance. The identity theorem uses the ordinary measure, which equals the corresponding generalized measure for the transformation by `transformed_measure22`. Thus $N$ is the residual ternary count after initial propagation in each application.

For a theorem of degree $d$, its real-valued estimate on the natural charge is $T\le K(v+100)^d2^{E\Psi(N)}$. Lemma 1 gives $L+1\le C(v+100)^3$, with a constant independent of the instance. Since $d\ge3$ and $2^{E\Psi(N)}\ge1$,

$$
T+L+1\le (K+C)(v+100)^d2^{E\Psi(N)}.
$$

Cubing yields $B\le A(K+C)^3(v+100)^{3d}2^{3E\Psi(N)}$. The relation $v\le L+1$ also gives a bound of the same degree in $L+1$ after changing its fixed coefficient. Both statements use the same promised inputs and the same residual $N$.

| **Article obligation and execution** | **Priced RAM degree $d$** | **Sufficient binary degree $3d$ in either $v+100$ or $L+1$** | **Sufficient coefficient of $\Psi(N)$** |
|:---|:---|:---|:---|
| L14, ordinary C65 | 10,320 | 30,960 | 386,547,056,640 |
| G05, generalized C65-G | 5,220 | 15,660 | 386,547,056,640 |
| G06, ordinary identity specialization | 5,220 | 15,660 | 386,547,056,640 |

Both conventions give a subexponential factor of order $2^{O(\Psi(N))}$ multiplied by a polynomial in the vertex count or the encoded length. The table gives the sufficient degrees for the stated promises. The identity degree applies to `program22`, the algorithm that uses identity correspondences. The older ordinary controller retains its own degree. The simulation does not assert equality of search order or of the returned colourings of these two algorithms. Each simulated machine reproduces its own certified source outcome.

### Evidence and scope

The premises are the three public theorems in [C65TimeBound20](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/blob/9018388031c8be726195937ab9dfe7c0681d4da1/SmallDiameterColoring/C65TimeBound20.lean), [C65GainTimeBound21](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/blob/9018388031c8be726195937ab9dfe7c0681d4da1/SmallDiameterColoring/C65GainTimeBound21.lean), and [C65IdentityTimeBound22](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/blob/9018388031c8be726195937ab9dfe7c0681d4da1/SmallDiameterColoring/C65IdentityTimeBound22.lean). The companion correspondence map identifies the literal transition, initialization, code and cost declarations used in the proof. The local source inspection used the pinned public checkout and the exact module bytes from the archived extension.

Round 23 gives the priced pointer boundary and its prefix bounds. Round 24 refines earlier loaders, arithmetic fragments and emission under specific interfaces. Round 25 ties the Boolean-expanded trace and wire length to the actual tariff. Round 26 supplies a concrete FinTM2, a checked table evaluator and a transition inventory for its own interface. The present argument deliberately simulates `rawStep` directly, using binary natural words and the unexpanded prefix input. Its elementary arithmetic is established above. It neither assumes the correctness of the Round 26 catalogue compiler nor uses that machine’s test totals as a complexity premise. In particular the earlier physical controller’s diagnostic for a missing procedure body is immaterial here: the conventional simulator performs lookup at the `retArgs` boundary, as the source does.

| **Category** | **Status for this appendix** |
|:---|:---|
| Previously verified in Lean | The three priced-RAM time bounds, correctness and materialized endpoints, the static-code and pointer infrastructure, the priced prefix estimates, semantic serialization and the individual binary results documented in rounds 23 to 26. |
| Proved here by conventional mathematics | Prefix parsing to the certified initial heap, compact representation at every reached boundary, all source transition cases on deterministic multitape bit storage, physical output by reference, and the cubic global overhead and three transferred time bounds. |
| Pending integral certification in Lean | A universal theorem for a concrete FinTM2 from input to output with the proved global tariff transfer. In particular the Round 26 parser, catalogue, frames and output loop still require their full source-to-machine refinement and global cost proof. |
| Remaining mathematical obligations | None identified for the conventional transfer on the stated input promises. Recognizing those promises and certifying the actual Round 26 machine are different specifications. |

## References

<a name="bib-DPR21"></a>

### Reference 1

M. Dębski, M. Piecyk and P. Rzążewski. *Faster 3-coloring of small-diameter graphs*. 29th Annual European Symposium on Algorithms (ESA 2021), LIPIcs 204, article 37. arXiv:2104.13860.

<a name="bib-DP18"></a>

### Reference 2

Z. Dvořák and L. Postle. *Correspondence colouring and its application to list-colouring planar graphs without cycles of lengths 4 to 8*. Journal of Combinatorial Theory, Series B 129:38–54, 2018. arXiv:1508.03437.

<a name="bib-GKS26"></a>

### Reference 3

C. Groenland, H. Koerts and S. Spirkl. *Faster 3-colouring algorithm for graphs of diameter 3*. 52nd International Workshop on Graph-Theoretic Concepts in Computer Science (WG 2026), LIPIcs 376, article 19. arXiv:2601.13072.

<a name="bib-IP01"></a>

### Reference 4

R. Impagliazzo and R. Paturi. *On the complexity of $k$-SAT*. Journal of Computer and System Sciences 62(2):367–375, 2001.

<a name="bib-MS16"></a>

### Reference 5

G. B. Mertzios and P. G. Spirakis. *Algorithms and almost tight results for 3-colorability of small diameter graphs*. Algorithmica 74(1):385–414, 2016. `doi:10.1007/s00453-014-9949-6`.

<a name="bib-SH26"></a>

### Reference 6

*ETH is dead, long live SH*. arXiv:2611.02650, 2026.

<a name="bib-mathlib"></a>

### Reference 7

The mathlib Community. *The Lean mathematical library*. Proc. 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367–381.

<a name="bib-lean4"></a>

### Reference 8

L. de Moura and S. Ullrich. *The Lean 4 theorem prover and programming language*. 28th International Conference on Automated Deduction (CADE-28), LNCS 12699, 625–635, 2021.
