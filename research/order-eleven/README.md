# Directed triangles through order eleven

**Research checkpoint, 19 December 2026.** The unrestricted Caccetta–Häggkvist triangle conjecture remains open here. [Twelve.lean](formal/Twelve.lean) gives the following finite result, called `Triangle.Strict.eleven_bound`. In every nonempty triangle-free orientation on at most eleven vertices, for every choice of strictly positive integer vertex weights, some vertex $x$ satisfies
$$
3w(O_x)+w_x\le w(V).
$$
With all weights one this says $3d^+(x)+1\le |V|$, which gives the triangle conjecture in these orders. This checkpoint makes no priority claim about the finite range. The [structural results](structural/notes.md) hold at arbitrary orders under the stated hypotheses.

## Setting

In a nonempty triangle-free oriented graph write $O_x,I_x,N_x$ for successors, predecessors and non-neighbors, excluding $x$. For the adjacency matrix $A$ indexed by tails put $M=3A+I-J$, where $J$ is all ones. See the [earlier directed-triangles project](../directed-triangles/README.md) for the definitions and the formal bound through order ten. A weighted obstruction has a positive integer vector $w$ with $Mw>0$. The hypothesis `Least` minimizes the order among such graphs. The hypothesis `Packed` also requires maximality under addition of edges. The level equations are $Mp=M^Tq=a\mathbf{1}$ for positive integral $p,q,a$ with common total $W=\sum p_i=\sum q_i$. Write $p(S)=\sum_{i\in S}p_i$.

## Earlier weight bounds

[Touch.lean](Touch.lean) proves `Triangle.Strict.Least.absorb_touch`. In the replacement lemma `Least.absorb`, if the deleted set $B$ has a common predecessor $x$, its row forces $2c>2p(B)-a$. For a surviving vertex $i$ outside the paying set, $3p(O_i\cap B)+c<p(B)+a$. Hence $2p(O_i\cap B)<a$. The earlier bound $2p_j\ge a$ leaves no target of $i$ in $B$. In particular a replacement of two successors of one vertex cannot omit any surviving row hitting just one of them.

[Low.lean](Low.lean) proves `Triangle.Strict.Least.unshared_mass`. Let $D$ be any set of vertices distinct from $x$ that do not send to $x$ and have no common predecessor with $x$. Then
$$
a\le p_x\quad\text{or}\quad a+p(D)\le 2p_x.
$$
For the proof suppose both fail. Put $d=p(D)>0$ and $t=\min(p_x,d)$. Use the weights $dp-tp\mathbf{1}_D$ on $V\setminus\{x\}$. They are nonnegative. A surviving row sending to $x$ loses $2dp_x$ from the deletion and gains $td$ because every entry toward $D$ is $-1$. Its new value is $d(a-2p_x+t)>0$. The remaining rows gain $dp_x$ from deletion and lose at most $2td$, leaving at least $d(a-p_x)>0$. This contradicts the earlier `Least.weak_proper`.

The same file proves `Least.indegree_two_price` and `Least.outdegree_two_price` at **every order**.
$$
|I_x|=2\implies p_x\ge a,\qquad |O_x|=2\implies q_x\ge a.
$$
For $I_x=\{u,v\}$ take $D=V\setminus(\{u,v\}\cup O_u\cup O_v)$. Since both $O_u$ and $O_v$ contain $x$, inclusion-exclusion and the two level equations give
$$
W+3p_x\le 2(p_u+p_v)+2a+3p(D).
$$
The earlier neutral-mass bound $9p(N_x)\ge 2(W+a)+p_x$ gives $9(p_u+p_v)\le4W-5a-7p_x$. Combining gives $W+41p_x\le 8a+27p(D)$. If $p_x<a$, the previous result yields $W+19a\le13p_x$, a contradiction. Reverse the graph to get the other claim.

The corollaries `Least.unshared_unique` and `Least.unshared_drop` describe what happens at $p_x<a$. There is at most one vertex $y$ distinct from $x$ that does not send to $x$ and has no common predecessor with $x$. Indeed two such vertices would have combined weight at least $a$. If such a $y$ exists, then $a+p_y\le2p_x$, hence $p_y<p_x$. There must be an edge $x\to y$, since otherwise the same argument at $y$ gives the reverse strict inequality.

## Lean proof at order eleven

The proof uses the [earlier bound through ten](../directed-triangles/ten.md). A failure at any order at most eleven would give a minimum weighted obstruction with as many arcs as possible at that order. The earlier bound forces its order to be exactly eleven. [LabelMax](formal/LabelMax.lean) turns such a graph into an `Opt` board. The last clause of the proof rules out every such board. The first conclusion is `Packed.twelve`. Minimization then removes the extra hypotheses in `eleven_bound`.

The theorem `triangle_iff_twelve` reduces the original problem to `TwelveCase`. This still requires a directed triangle for all orders at least twelve under `FinalClass` and the two `SideLimits` conditions. The [audit](formal/audit.txt) displays these hypotheses. A weighted obstruction chosen in the reduction need not have the order of the original graph.

The [checker](verify.py) builds a CNF from necessary conditions. To see why every packed obstruction of order eleven would give a satisfying assignment, label its vertices $0,\dots,10$ as described below.

1. In `Graph.graph`, assign the arc variables the actual edges and the path variables the actual length-two reachability relation. Use true conjunctions for the path witnesses. Loops, opposite arcs and triangles are absent. Each missing pair has a length-two path in both directions and each edge lies on a directed four-cycle by the previous packed-graph results. The clauses tagged `deg` omit one possible neighbor at a time. They hold by `Packed.through_thirteen` and reversal. In `lexical` the non-neighbor bits are the true non-neighbor relation. At least two are available in every row by `Least.two_neutrals`.
2. Signed reflection says $Mz\ge0\Rightarrow z\ge0$ and likewise for the transpose. For every $S$ of size $3k+1$ with $k=1,2,3$, a row must have more than $k$ successors in $S$. Otherwise $z=-\mathbf{1}_S$ violates reflection. The same holds in reverse. In `Graph.test`, assign the row bits to these strict comparisons. Every marked row still hits $S$ after removing any $k$ members. In particular the size-ten test gives some vertex of outdegree at least four.
3. Among all labelings maximize the binary word listing $(A_{ij},A_{ji})$ for $i<j$ in lexicographic order of pairs. Its first four pairs must be $(1,0)$ since this prefix is attainable and no pair is larger. This gives the four fixed arcs out of 0. Each transposition can only decrease the word or leave it unchanged. Compare the original with that transposed word, skipping unaffected positions and ending after the pair of exchanged vertices. In [Gates](formal/Gates.lean) the comparison bit asserts a winning comparison on the remaining suffix. This holds initially by maximality. A winning suffix forces the first original bit to dominate the transposed bit. If they agree, the shorter suffix also wins. These are the three clauses per bit in `lexical`. A truncated comparison suffices because only necessary conditions are used.
4. Each entry in [weights.txt](weights.txt) gives signed weights $w$ with a positive entry and reference rows $H_i$. The checker verifies $3w(H_i)+w_i\le\sum w_j$ exactly for each row. If the corresponding clause failed, every positive-weight neighbor missing from $H_i$ would remain missing and every negative-weight neighbor present would remain present. Thus $w(O_i)\le w(H_i)$, so $M(-w)\ge0$, contradicting reflection. The rows need no graph assumptions. The witnesses were found by alternating a SAT model and integer elimination. Completeness of that search is immaterial.
5. Each derived clause is checked by reverse unit propagation. Assume all target literals false and visit the cited earlier clauses in order. At most one literal can remain in each cited clause. If one remains, its negation is now false. If none remains, a contradiction has been established. Only then can the target enter the table. Clause deletion hints can be ignored because earlier conclusions remain valid. The final target must be empty.

### What the kernel checks

The original Python run used 18,645 variables, 222,509 initial clauses and 686,977 derived clauses. The Lean proof uses a separate CaDiCaL 2.1.2 run with `--stabilizeonly`. Starting at the empty clause, tracing the references backward from this run keeps 55,056 input clauses, including 319 of the 327 signed witnesses, and 151,823 of 675,792 derived clauses. These require 4,395,720 references. [Search statistics](experiments/README.md) preserve the comparison.

[BoardEleven](formal/BoardEleven.lean), [GraphEleven](formal/GraphEleven.lean) and [HitsEleven](formal/HitsEleven.lean) define the propositions about an actual board and prove the graph conditions. [ScoresEleven](formal/ScoresEleven.lean) and [WitnessEleven](formal/WitnessEleven.lean) check signed row bounds using integer arithmetic. [RulesEleven](formal/RulesEleven.lean) and [DeriveEleven](formal/DeriveEleven.lean) construct Lean theorem declarations. Each deduction uses earlier proofs and the negations of the target literals to obtain a contradiction. The empty clause supplies a proof of `False` for an arbitrary `Opt` board. This construction needs neither a solver axiom nor a general correctness theorem for the Python programs. Even if the instructions omit useful constraints, Lean still requires an actual proof of the contradiction from the board.

## Reproduction

From this directory use Bash, Python 3.11 or later with assertions enabled, GNU coreutils, and the pinned Lean 4.34.1 environment with the [base project](../directed-triangles/README.md) dependencies and Mathlib cache. The solver is needed only for rediscovery and the historical runs below. Allow several GB of scratch space. The full replay compiles many large proofs.

```sh
bash replay-proof.sh
```

The script stages the earlier extensions, checks the six structural modules and reconstructs 30 Lean modules from [the compressed trace](formal/reduced.lrat.xz). It builds the order-eleven proof and compares the [local replay](formal/kernel-local.txt) and axiom audit against this checkpoint. It then requests a fresh kernel replay. **The fresh replay was interrupted at the pause request.** Compilation, the local kernel replay and the axiom audit passed. A fresh replay result has yet to be recorded. To run just the six structural modules use `bash replay-proof.sh --structural`. For the independent Python replay or to generate the reduced trace again, respectively, use

```sh
python3 -B -S formal/certificate.py
python3 -B -S formal/certificate.py --rediscover
```

The second command expects the same solver version and checks byte equality. The [block plan](formal/blocks.txt) lists the module, first and last renumbered clauses, and number of references or input records. Large instruction files, compiled modules and full solver traces can be regenerated locally.

## Historical runs

Run these commands from this folder. The computational check needs Python 3.11 or newer with assertions enabled and CaDiCaL 2.1.2 on PATH. Lean 4.34.1 bundles this solver. No Python packages are needed.

```sh
sha256sum --check --quiet SHA256SUMS
python3 -S verify.py | diff -u verification.txt -
```

The solver writes its text LRAT proof in a temporary directory. The verifier also accepts a previously generated text proof as a positional argument. Other solver versions may choose a proof that uses steps beyond the supported reverse unit propagation fragment.

For the earlier `Touch` and `Low` modules use a copy of the repository's `research/directed-triangles` project, prepared with its pinned Lean 4.34.1 toolchain, dependencies and Mathlib cache. Pass that project's root directory as the argument. The script builds Descent, compiles the extension dependencies in a temporary directory and runs the kernel checker on both new modules. The [saved Lean log](lean.txt) lists the six results and their axiom dependencies. The existing project has separate instructions for auditing all earlier results. A local replay can optionally supply the path to an existing compiled extension directory as a second argument.

```sh
bash replay-lean.sh ../directed-triangles
```

### Reducing the default solver trace

[trim.py](trim.py) follows the proof references backward from the first empty clause. It keeps the original numbering and the full set of base clauses. With the solver listed above, the resulting proof cites 57,775 base clauses including 318 signed witnesses. It replays 173,120 derived clauses. These counts depend on the solver run. The trimmed trace has gaps in its clause numbers and is intended for the included checker.

```sh
python3 -B -S trim.py | diff -u trimmed.txt -
```

An optional output path, for example `python3 -B -S trim.py reduced.lrat`, retains the shorter proof for inspection. Use an unused filename in a scratch directory. These counts describe the earlier default solver run. The formal replay above uses the shorter proof from the stabilized run.
