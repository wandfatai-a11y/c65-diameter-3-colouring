# A binary multitape simulation of the certified C65 executions

Companion appendix for ordinary C65, C65-G, and the ordinary identity specialization. Public RAM source revision `9018388031c8be726195937ab9dfe7c0681d4da1`. Binary extension reference `17c736ee49f3aac0f32944ed48cfb0057746f919`.

## Statement and computational model

**Theorem.** On the promised inputs specified below, each of the three published priced-RAM executions admits a deterministic multitape Turing-machine implementation that decides the same instance and writes the same reconstructed colouring. Let $v$ be the number of vertices, $L$ the input bit length, and $T$ the total certified RAM tariff, including the initialization tariff. A single constant $A>0$ suffices for the three fixed programs, with binary running time
$$
B\le A(T+L+1)^3.
$$
Here time counts elementary tape transitions. The machine requires neither $T$ nor an upper bound on the number of transitions as input. This is a conventional mathematical theorem about an explicitly described simulator. The universal Lean refinement for the Round 26 controller remains open.

Fix one program and its entry expression throughout a simulation. An instruction on a multitape Turing machine sees one symbol on each of a fixed number of tapes, modifies these symbols, moves each head by at most one, and changes a finite control state. We first describe work tapes with a fixed finite alphabet containing bit symbols and boundary markers. To obtain binary work tapes, encode each work symbol, including logical blank, by a fixed-length binary block. Physical unused cells are initially blank. On the first visit to an unwritten block, its blanks represent logical blank. A transition reads and rewrites a bounded number of blocks and advances each head by at most one block. Storing the symbols of these blocks in finite control and tracking the block position gives a constant number of elementary bit-tape transitions per work-alphabet transition. The separate input and output tapes carry the stated bit strings directly, with the physical blank marking the end of input. Scans in this appendix refer to monotone head moves to marked boundaries and back. Copying or clearing a region of $w$ symbols takes $O(w+1)$ moves, with a separate tape when a copy is needed.

## Lemma 1. Input and exact initialization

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

## Lemma 2. Configuration representation and prefix bounds

The heap is a sequence of tagged records in increasing allocation order. Address zero denotes nil outside the heap. An atom stores a framed binary natural. A pair stores two independently framed binary addresses. The $j$-th record has address $j$. There is no copying of the records pointed to by a pair. Code is finite: assign fixed identifiers to the entry, procedure bodies, subexpressions, argument-list tails, procedure labels and binary opcodes that appear in the fixed program. A call table selects the first matching label, as `lookup` does. The remaining tapes store the mode tag, its reference and code fields, and the stack from top to bottom as tagged records. Stack records include the fixed identifiers and references carried by their constructors. Registers used for tape routines contain only bits, finite tags, copied fields, binary counters and arithmetic scratch. The simulated modes are `eval`, `args`, `retArgs` and `ret`. No continuation is an unbounded code object on tape.

Write $I$ for the initialization charge, $t$ for the successful-step charge of an arbitrary prefix after initialization, and $H$ for its heap. The published execution satisfies $I+t\le T$. The RAM heap size `bits H` is one plus the sum over its cells of $b(a)+3$ for an atom and $b(p)+b(q)+3$ for a pair. Each allocation appends precisely one cell, and its tariff includes at least that cell's size. Nil initialization leaves the heap unchanged. Induction on the input constructors gives $\mathrm{bits}(H_0)\le 1+I$. At any successful raw transition, an allocation increases this heap measure by at most the raw tariff, and a nonallocating transition leaves it unchanged. Thus
$$
\mathrm{bits}(H)\le1+I+t
$$
for every prefix. This uses the initialization inequality and the priced-transition growth inequality. They also bound the number of heap cells. Framing doubles each natural payload and adds a constant number of symbols per field and per cell. Therefore the actual heap tape length is $O(I+t+1)$.

The `saveCost` charged by every successful step includes both the successor mode size and the full successor stack size. In those measures, the variable fields contribute their binary lengths, with a fixed overhead per constructor and the code-width summands. For our fixed code, the binary identifiers use only a fixed number of symbols. All other fields use the framing above. The actual mode and stack tape lengths are bounded by a constant times the respective size measures. At a noninitial boundary their sum is therefore $O(t+1)$. The initial stack is empty, and its initial mode root is at most the number of initialized cells. The initial mode needs only $O(I+L+1)$ bits. The fixed dictionary suffices at every reachable boundary because each installed expression is the entry, a child subexpression, a static argument tail, or a first-match procedure body. An induction on the transition rules preserves this property. Heap references in pairs are to previously allocated cells, including zero. The same induction preserves validity of live references since a read returns an existing field and all allocations use existing references or literal atoms. This is the compact pointer representation whose construction from source evaluation is verified by `eval_pointer_execution`. The bound used here applies to prefixes, including the stack at each prefix.

Set $S=T+L+1$. A complete stored configuration has length $O(S)$ at each certified boundary. The retained input or vertex field costs at most $O(L+1)$. Below, every work operation also uses at most $O(S)$ space after initialization, including temporary arithmetic words and a fixed number of copies of tape regions. Neither the simulator nor its parser allocates a tape region of size $T$ in advance.


## Lemma 3. Local simulation of the machine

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

## Lemma 4. Output by reference

The ordinary theorem returns a heap reference representing `answerVal20 (articleSolve18 G s)`. The generalized theorem uses `answerVal21 (articleSolve18 (decode19 s))` in its own namespace. The identity theorem uses `answerVal21 (solve22 G s)`. Both answer-value functions return nil when no colouring is found. On success they return a pair whose first field is the value `colorWords20 (coloringWords20 f)` and whose second field is nil. The inner value is a list of natural atoms in the order of `List.finRange v`. The wrapper and the list spine consist of pairs, while the colours are atoms. The certified algorithm has already reconstructed the colouring at the original vertex indices.

If the returned reference is zero, write the bit $0$. Otherwise read the wrapper, require a pair with right reference zero and write $1$. For each of the $v$ vertices, read the pair at the current spine reference, then the atom at its first field. For colour $a\in\{0,1,2\}$ write $[a=1,a=2]$ and continue at the right field. Check that the list terminates at zero. After $j$ iterations the current reference represents the suffix starting at vertex $j$, and the output contains exactly the encodings for the first $j$ vertices. This follows by induction from the actual heap reads required by the inductive relation `Represents`. A valid empty success has an allocated wrapper with both fields zero, and its output is $1$. The rejected case at root zero emits $0$. A malformed output is a separate fault and is excluded by the certified final representation.

A successful output has $2v+1$ bits. There are at most $2v+1$ heap reads and $O(v+1)$ counter updates and written bits. Since $v\le L+1$, this costs $O((v+1)S^2)\subseteq O(S^3)$. Only the wrapper, the list spine and the individual colour atoms are read, so no general traversal or unfolding of the heap DAG is needed. The semantic traversal is the one characterized by `Round23IO.readAnswer`. The proof here realizes that traversal on physical tapes and charges its cost.



## Lemma 5. Global composition

Let $R$ be the number of successful priced steps in the certified trace. Each successful step includes at least the unit term of `saveCost`, so $R\le T$. By Lemma 1 the simulator starts in the exact encoded initial configuration. Lemma 3 preserves the representation at each of the $R$ boundaries, by induction on that trace. At the empty-stack return, Lemma 4 writes the specified binary answer and the machine halts. The construction is deterministic at the tape level as each phase uses a deterministic local rule and each called body is selected by first match. The Lean soundness, completeness and reconstruction statements therefore apply to its output. The total number of moves, including setup and the transition into the halting state, satisfies
$$
B\le C_0(L+1)^3+C_1(R+1)S^2+C_2(v+1)S^2\le A S^3.
$$
The constants in the first inequality are from the grammar, the fixed tape operations, program dictionaries, maximum static argument index and output convention. The second inequality uses $R+1\le S$ and $v+1\le L+2\le 2S$. Take the largest resulting constant for the three fixed programs and include the fixed alphabet-to-bits overhead. This yields an absolute $A$, with no dependence on the input or recursion. The reduction simulates a single global RAM trace. Work for recursive calls is already in its tariff, so no independent polynomial factor is multiplied at each recursion level.

## Applications to C65, C65-G and identity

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

| Article obligation and execution | Priced RAM degree $d$ | Sufficient binary degree $3d$ in either $v+100$ or $L+1$ | Sufficient coefficient of $\Psi(N)$ |
|---|---:|---:|---:|
| L14, ordinary C65 | 10,320 | 30,960 | 386,547,056,640 |
| G05, generalized C65-G | 5,220 | 15,660 | 386,547,056,640 |
| G06, ordinary identity specialization | 5,220 | 15,660 | 386,547,056,640 |

Both conventions give a subexponential factor of order $2^{O(\Psi(N))}$ multiplied by a polynomial in the vertex count or the encoded length. The table gives the sufficient degrees for the stated promises. The identity degree applies to `program22`, the algorithm that uses identity correspondences. The older ordinary controller retains its own degree. The simulation does not assert equality of search order or of the returned colourings of these two algorithms. Each simulated machine reproduces its own certified source outcome.

## Evidence and scope

The premises are the three public theorems in [C65TimeBound20](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/blob/9018388031c8be726195937ab9dfe7c0681d4da1/SmallDiameterColoring/C65TimeBound20.lean), [C65GainTimeBound21](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/blob/9018388031c8be726195937ab9dfe7c0681d4da1/SmallDiameterColoring/C65GainTimeBound21.lean), and [C65IdentityTimeBound22](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/blob/9018388031c8be726195937ab9dfe7c0681d4da1/SmallDiameterColoring/C65IdentityTimeBound22.lean). The companion correspondence map identifies the literal transition, initialization, code and cost declarations used in the proof. The local source inspection used the pinned public checkout and the exact module bytes from the archived extension.

Round 23 gives the priced pointer boundary and its prefix bounds. Round 24 refines earlier loaders, arithmetic fragments and emission under specific interfaces. Round 25 ties the Boolean-expanded trace and wire length to the actual tariff. Round 26 supplies a concrete FinTM2, a checked table evaluator and a transition inventory for its own interface. The present argument deliberately simulates `rawStep` directly, using binary natural words and the unexpanded prefix input. Its elementary arithmetic is established above. It neither assumes the correctness of the Round 26 catalogue compiler nor uses that machine's test totals as a complexity premise. In particular the earlier physical controller's diagnostic for a missing procedure body is immaterial here: the conventional simulator performs lookup at the `retArgs` boundary, as the source does.

| Category | Status for this appendix |
|---|---|
| Previously verified in Lean | The three priced-RAM time bounds, correctness and materialized endpoints, the static-code and pointer infrastructure, the priced prefix estimates, semantic serialization and the individual binary results documented in rounds 23 to 26. |
| Proved here by conventional mathematics | Prefix parsing to the certified initial heap, compact representation at every reached boundary, all source transition cases on deterministic multitape bit storage, physical output by reference, and the cubic global overhead and three transferred time bounds. |
| Pending integral certification in Lean | A universal theorem for a concrete FinTM2 from input to output with the proved global tariff transfer. In particular the Round 26 parser, catalogue, frames and output loop still require their full source-to-machine refinement and global cost proof. |
| Remaining mathematical obligations | None identified for the conventional transfer on the stated input promises. Recognizing those promises and certifying the actual Round 26 machine are different specifications. |

