# Research handoff · 20 December 2026

**Cycle 29.** The full statements of Frankl, the directed triangle case of Caccetta–Häggkvist, and Bermond–Thomassen remain unresolved in this repository. The [source check](sources/NOTES.md) records the candidates and the limits of the search.

## Frankl’s union-closed sets conjecture

The [original statement](frankl/Frankl/Base.lean) allows the empty set and requires a nonempty member. A [least weighted failure](frankl/weighted.md) has the fewest active elements among weighted failures in the same ambient type. Its row weights are nonnegative and weakly increasing under inclusion. All frequencies are below half the total weight $W$.

[Cube.joint_face](frankl/JointFace.lean) completes and strengthens the previous local argument. Under a cap of $(d-1)W/(2d)$ on every frequency, each nonempty coordinate set $D$ has a connected component of size $L$ satisfying $L^d>4^{|D|}$ in the positive-weight rows excluding the two extreme rows. Edges change one coordinate of $D$. In that component there is a row to which more than $|D|/d$ elements of $D$ can be added in any combination. Each such element has a designated partner that is missing and cannot be added individually at the base row. [The partners](frankl/Simultaneous.lean) are chosen before $D$.

At $d=7$ the previous bound forces every frequency to equal $3W/7$. For any deleted coordinate $x$, the [profile matching](frankl/ProfileMatching.lean) preserves all choices simultaneously. [Boundary.four_high](frankl/TopPairs.lean) forces at least four repeated traces of maximum upper weight. Neither condition rules out equality.

**Next steps.** For a projected common law, every paired trace of positive load contains every choice. Study the full choice profile at a fixed upper weight. A full-load source there needs a distinct lighter-load paired trace with the same profile and weight. The common law on rows avoiding $x$ charges both of these traces at full load. Use [Boundary.high_count](frankl/TopPairs.lean) to compare their number with the remaining paired traces. For a nonempty proper profile [Boundary.profile_count](frankl/ProfileMatching.lean) already gives exact equality between paired and upper-only counts. Separately, try to bound the component size or the number of simultaneous additions when $D$ is closed under the partner map. No such upper bound is assumed.

[Guide and reproduction](frankl/README.md) · [audit of 1,017 theorem declarations in 109 modules](frankl/audit.txt) · [counterexample to a covering lemma](frankl/CoveringCheck.lean)

## Directed triangles

The [target](directed-triangles/Triangle.lean) asks for a directed triangle in every nonempty finite oriented graph with minimum outdegree at least one third of its order. The reduction selects a triangle-free weighted obstruction of minimum order and then maximizes the number of arcs. The order of this weighted obstruction can differ from the order of the original graph.

**Completed in cycle 28.** [`eleven_bound`](order-eleven/formal/Twelve.lean) proves that for every nonempty triangle-free orientation on at most eleven vertices and every positive integer weighting, some vertex $v$ satisfies $3w(O_v)+w_v\le w(V)$. With unit weights this gives the usual triangle bound through eleven. [`Packed.twelve`](order-eleven/formal/Twelve.lean) is the corresponding lower bound on the order of a hypothetical minimum weighted obstruction maximal in arcs. [SixSide](directed-triangles/side/SixSide.lean) still forces at least fourteen vertices if such a graph has a unique successor at some vertex.

**Verification.** All 41 order-eleven modules compiled and passed local kernel replay. The fresh kernel replay of `Twelve` and all its imports passed on 20 December 2026. From `research/order-eleven`, run `bash replay-proof.sh` with the [base project](directed-triangles/README.md) dependencies. The [proof guide](order-eleven/README.md) distinguishes the default solver run from the stabilized trace used for Lean. The [audit](order-eleven/formal/audit.txt) covers 207,295 theorem declarations in 41 modules, including 206,879 clauses and 319 signed witnesses. The generator supplies proof instructions. Lean checks the actual terms. The [structural audit](order-eleven/structural/audit.txt) covers another 98 declarations in seven modules, independently of order eleven. For just those seven modules use `bash replay-proof.sh --structural`. The component checks were run in the working environment. The combined replay script packages those commands for a clean checkout and has yet to be run end to end.

**Remaining gap.** [`triangle_iff_twelve`](order-eleven/formal/Twelve.lean) leaves all orders at least twelve under the displayed structural constraints. The [new weight lemmas](order-eleven/structural/notes.md) prove strict level bounds at indegree or outdegree two. If after deleting one vertex every surviving vertex meets the weighted threshold, the original order must be $2\bmod 3$ and the surviving arc count must pass a mod-nine test. This excludes only the deletion scenario at orders twelve and thirteen. No argument yet forces that scenario.

**Cycle 29.** The [fractional cover bound](order-eleven/structural/Fractional.lean) proposed in cycle 28 is now proved. For every vertex $x$, the same positive weights on its predecessors bound the fraction sending to any $y\ne x$ strictly below $p_x/(a+p_x)$. Therefore if every predecessor of $x$ sends to targets of total cost at least $B>0$, where $c_x=0$ and all costs are nonnegative integers, then $Ba<(\sum_j c_j-B)p_x$. See the [derivation](order-eleven/structural/notes.md#fractional-covers-and-a-simultaneous-bound). This proof requires only minimality and the level equations.

**Remaining directions.** A vertex with $p_x\le a$ would rule out every fractional cover of cost at most two. Try to force both such a vertex and a cheap cover using the structural restrictions, or study the case when every level weight exceeds $a$. The deletion argument still needs a way to produce its required weights. The [experiment notes](order-eleven/experiments/README.md) record the trace comparison and literature refresh. Keep Singmaster discarded.

## Bermond–Thomassen

The [exact conjecture](bermond-thomassen/README.md) concerns $k$ vertex-disjoint directed cycles in a loopless digraph with minimum outdegree at least $2k-1$. Opposite arcs are allowed. The [formal bound](bermond-thomassen/Packing.lean) applies to oriented graphs. If an inclusion-maximal packing has $j$ triangles and the minimum outdegree is at least $d$, then $r=\max(0,d-3j)$ satisfies $r(r+1)\le n(n-1-2d)$. [Missing](bermond-thomassen/Missing.lean) applies the second-neighborhood result to induced subgraphs after successive deletions.

**Next steps.** At $d=2k-1$ the estimate stops giving information once $3j\ge d$. Work on a packing of $k-1$ cycles of minimum total length. The complement in a counterexample would be acyclic. The sink exchange in the [research note](bermond-thomassen/README.md) is informal. Check the reduction to oriented graphs and the exchange for arbitrary cycle lengths before using them.

## Publication standard

The 13 manuscripts retain their existing coverage notes. Before drafting a new paper, compare its unrestricted theorem with the original source, review the proof independently and complete the Lean verification without holes, added axioms or unchecked computations. Update both [paper lists](../PAPERS.md) after checking the paper and its sources. The [historical archive](archive/) ends at cycle 26. This handoff and the live source directories record the later work.
