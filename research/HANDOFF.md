# Research handoff · 19 December 2026

**Active research.** The full statements of Frankl, the directed triangle case of Caccetta–Häggkvist, and Bermond–Thomassen remain unresolved in this repository. The [source check](sources/NOTES.md) records the candidates and the limits of the search.

## Frankl’s union-closed sets conjecture

The [original statement](frankl/Frankl/Base.lean) allows the empty set and requires a nonempty member. A [least weighted failure](frankl/weighted.md) has the fewest active elements among weighted failures in the same ambient type. Its row weights are nonnegative and weakly increasing under inclusion. All frequencies are below half the total weight $W$.

[Cube.joint_face](frankl/JointFace.lean) completes and strengthens the previous local argument. Under a cap of $(d-1)W/(2d)$ on every frequency, each nonempty coordinate set $D$ has a connected component of size $L$ satisfying $L^d>4^{|D|}$ in the positive-weight rows excluding the two extreme rows. Edges change one coordinate of $D$. In that component there is a row to which more than $|D|/d$ elements of $D$ can be added in any combination. Each such element has a designated partner that is missing and cannot be added individually at the base row. [The partners](frankl/Simultaneous.lean) are chosen before $D$.

At $d=7$ the previous bound forces every frequency to equal $3W/7$. For any deleted coordinate $x$, the [profile matching](frankl/ProfileMatching.lean) preserves all choices simultaneously. [Boundary.four_high](frankl/TopPairs.lean) forces at least four repeated traces of maximum upper weight. Neither condition rules out equality.

**Next steps.** For a projected common law, every paired trace of positive load contains every choice. Study the full choice profile at a fixed upper weight. A full-load source there needs a distinct lighter-load paired trace with the same profile and weight. The common law on rows avoiding $x$ charges both of these traces at full load. Use [Boundary.high_count](frankl/TopPairs.lean) to compare their number with the remaining paired traces. For a nonempty proper profile [Boundary.profile_count](frankl/ProfileMatching.lean) already gives exact equality between paired and upper-only counts. Separately, try to bound the component size or the number of simultaneous additions when $D$ is closed under the partner map. No such upper bound is assumed.

[Guide and reproduction](frankl/README.md) · [audit of 1,017 theorem declarations in 109 modules](frankl/audit.txt) · [counterexample to a covering lemma](frankl/CoveringCheck.lean)

## Directed triangles

The [target](directed-triangles/Triangle.lean) asks for a directed triangle in every nonempty finite oriented graph with minimum outdegree at least one third of its order. The reduction selects a triangle-free weighted obstruction of minimum order and then maximizes the number of arcs. The order of this weighted obstruction can differ from the order of the original graph.

The [earlier Lean project](directed-triangles/README.md) covers all weighted cases through order ten. A unique successor forces at least fourteen vertices by [SixSide](directed-triangles/side/SixSide.lean). At any order, [Low](order-eleven/Low.lean) proves that indegree two forces the level weight $p_x$ to be at least the common gain $a$. Reversal gives $q_x\ge a$ for outdegree two. When $p_x<a$ there is at most one vertex $y$ distinct from $x$ that neither sends to $x$ nor has a common predecessor with $x$. Such a vertex is a successor with strictly smaller $p$-weight. [Touch](order-eleven/Touch.lean) rules out a proposed saving when replacing vertices with a common predecessor.

The [order-eleven check](order-eleven/README.md) uses 327 signed inequalities and a propositional proof. The arithmetic and 686,977 deductions were replayed outside Lean. A [backward pass](order-eleven/trim.py) gives a separately checked trace of 173,120 deductions with the same initial clause numbering. **Next steps.** Use the earlier [order-ten construction](directed-triangles/ten.md) as a reference. Prove the relabeling and symmetry constraints in Lean, transfer the graph hypotheses to the remaining clauses and replay a checked trace there. The computational exclusion cannot yet raise the formal bound.

## Bermond–Thomassen

The [exact conjecture](bermond-thomassen/README.md) concerns $k$ vertex-disjoint directed cycles in a loopless digraph with minimum outdegree at least $2k-1$. Opposite arcs are allowed. The [formal bound](bermond-thomassen/Packing.lean) applies to oriented graphs. If an inclusion-maximal packing has $j$ triangles and the minimum outdegree is at least $d$, then $r=\max(0,d-3j)$ satisfies $r(r+1)\le n(n-1-2d)$. [Missing](bermond-thomassen/Missing.lean) applies the second-neighborhood result to induced subgraphs after successive deletions.

**Next steps.** At $d=2k-1$ the estimate stops giving information once $3j\ge d$. Work on a packing of $k-1$ cycles of minimum total length. The complement in a counterexample would be acyclic. The sink exchange in the [research note](bermond-thomassen/README.md) is informal. Check the reduction to oriented graphs and the exchange for arbitrary cycle lengths before using them.

## Publication standard

The 13 published papers retain their existing coverage notes. Before drafting a new paper, compare its unrestricted theorem with the original source, review the proof independently and complete the Lean verification without holes, added axioms or unchecked computations. Update both [paper lists](../PAPERS.md) after checking the paper and its sources. The [historical archive](archive/) ends at cycle 26. This handoff and the live source directories supersede its pause notice.
