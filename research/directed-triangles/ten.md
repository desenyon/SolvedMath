# The directed-triangle bound through ten vertices and a weighted separator bound

Private Lean research checkpoint, 17 December 2026. **The unrestricted Caccetta–Häggkvist triangle problem remains open in this work.** This guide records a finite theorem and necessary conditions at all orders. There is no paper or priority claim.

## The finite result

[Triangle.Strict.ten_bound](ten/Eleven.lean) proves the following. In every nonempty triangle-free oriented graph on at most ten vertices, for any positive integer weights $w$, some vertex $v$ satisfies
$$
3w(O_v)+w_v\le w(V).
$$
Here $O_v$ denotes the successors of $v$, $I_v$ its predecessors and $w(S)$ the sum of weights in $S$. All weights equal to one give outdegree strictly below one third of the order. No minimum indegree, maximality or regularity is assumed in this theorem.

The unrestricted [Triangle.TriangleCase](Triangle.lean) asks whether minimum outdegree at least one third of the order of a nonempty oriented graph forces a directed triangle. This is the length-three case of [Grzesik, Jaworska and Kuc, Conjecture 1.1 on page 1](https://arxiv.org/pdf/2611.22909#page=1). Loops and opposite pairs already give shorter cycles in a general digraph. [Triangle.Strict.triangle_iff_eleven](ten/Eleven.lean) reduces that statement to a structured class of order **at least eleven**. The remaining orders are unbounded.

## The proof at order ten

Write $M=3A+I-J$, where $A$ is adjacency, $I$ the identity and $J$ the all-ones matrix. The [weighted reduction](weighted.md) minimizes the number of vertices of an obstruction with $Mw>0$ and then maximizes its number of arcs. It uses earlier [local inequalities](local-bounds.md) and a score comparison based on [OpenAI's second-neighborhood result](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/173.md). The [nine-vertex theorem](nine.md) forces the chosen graph to have at least ten vertices. For order ten, [Labels](ten/Labels.lean) defines two ways to name all its vertices. [SortFour](ten/SortFour.lean) orders small groups by removing sinks and handles the directed square separately.

1. [WideCase](ten/WideCase.lean) covers graphs with no vertex of outdegree one. Both minimum degrees are at least two. The negative indicator test on all ten vertices supplies a vertex 0 with four or more successors. Label four of these 1 through 4, two non-neighbors 6 and 7, and two predecessors 8 and 9. The remaining label is 5. A backward edge among the first four successors is allowed only to close a directed square. The proof also orders the non-neighbors and predecessors.
2. [ThinCase](ten/ThinCase.lean) starts with the sole successor $0\to1$. The [earlier side bounds](eight.md) and the partition force $U=O_1$ and $L=I_0$ to have exactly four vertices each. A previous [escape lemma](sides/Escape.lean) yields a cross edge $6\to2$ from $L$ to $U$ and two further edges $2\to3\to4$ in $U$. Ordering the other three members of $L$ suffices. The argument covers every possible internal graph on either side.

[TenGraph](ten/TenGraph.lean), [TenHits](ten/TenHits.lean) and [Pins](ten/Pins.lean) supply the path, degree, subset and labeling conditions. Both cases use signed reflection, the implication $Mz\ge0\Rightarrow z\ge0$ for signed integer vectors $z$. For a set of $3k+1$ vertices some vertex must send at least $k+1$ edges into that set, since otherwise the negative indicator contradicts reflection. This also applies in reverse.

[SignedRows](ten/SignedRows.lean) excludes whole families of edge patterns with a single witness. Take a signed vector $w$ with $w_0>0$ and reference rows $H_i$ satisfying $3w(H_i)+w_i\le w(V)$. If each missing positive-weight neighbor stays absent and each present negative-weight neighbor stays present, then $w(O_i)\le w(H_i)$ for all rows. Now $M(-w)\ge0$ contradicts reflection at vertex 0. The reference rows need no graph assumptions.

[WitnessTerm](ten/WitnessTerm.lean), [ClauseRule](ten/ClauseRule.lean) and [ClauseProof](ten/ClauseProof.lean) build Lean terms from the untrusted traces. The [wide proof](ten/WideProof.lean) uses four signed witnesses and 8,877 derived clauses. The [thin proof](ten/ThinProof.lean) uses 80 witnesses and 4,363 derived clauses. Four additional thin witnesses are included only to reproduce the original search input. Each clause is a theorem taking the complements of its literals as premises. The two final empty clauses rule out both labelings. All deductions, including the signed integer comparisons and transfer from actual graphs, are kernel checked. Neither solver output nor completeness of a search is a premise.

## Bounds at arbitrary orders

These results concern a hypothetical minimum weighted obstruction with the arc choice above. The [level systems](strict/Levels.lean) give positive integer vectors $p,q$ of common total $W$ with $Mp=M^Tq=a\mathbf{1}$ for $a>0$.

Delete an arbitrary set $B$. Starting with a nonempty set $S$ disjoint from $B$, let $S_t$ consist of the vertices reachable within $t$ steps while avoiding $B$. Define $D_p(X)=W+a-3p(B)-p(X)$. [Levels.wave_bound](reach/Reach.lean) gives
$$
3^t D_p(S_t)\le 2^t D_p(S)
$$
whenever $S_t\ne V$. Indeed every outgoing edge of $S_t$ reaches $S_t$, its new layer or $B$. The proper-set inequality bounds $W+a$ by $p(S_t)$ plus three times the weight of the new layer and $B$. This yields the factor $2/3$ in one step. The deficit can be negative. The bound is informative in particular while the deficit is positive.

For nonempty disjoint $S,T$ partitioning $V\setminus B$ with **no edge from $S$ to $T$**, [Levels.cut_weight](reach/CutWeight.lean) proves
$$
2a+\sum_{i\notin B}\min(p_i,q_i)\le 2(p(B)+q(B)),
\qquad (|V\setminus B|+4)a\le 4(p(B)+q(B)).
$$
The forward process from $S$ is stationary, as is the reverse process from $T$. Apply the two bounds, charging only the smaller of the two weights on each surviving vertex. The second inequality uses $2p_i,2q_i\ge a$. [Levels.two_waves](reach/Separator.lean) treats disjoint forward and reverse reachable sets after a finite number of steps, even if the starting sets leave other undeleted vertices uncovered.

## Replay

For the combined project see [the current instructions](README.md).
