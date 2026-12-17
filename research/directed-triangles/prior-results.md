# Directed triangles, weighted expansion and prime patterns

**Private Lean 4.34.1 checkpoint, 17 December 2026.** The directed-triangle case of the Caccetta–Häggkvist conjecture remains unresolved in this project. This checkpoint contains two complementary results and their proofs. There is no claim of priority. Reproduction instructions appear at the end.

## How far below the minimum outdegree can the indegrees fall?

Suppose a nonempty finite oriented graph has $n$ vertices, no directed triangle and minimum outdegree at least $d>0$. For any nonnegative integer $b$, define the total indegree shortfall

$$S_b=\sum_{v}\max(0,b-\deg^-(v)).$$

[Triangle.seven_shortage](weight/Improved.lean) proves

$$2S_b\ \ge\ 7(2d+b+1-n)\qquad\text{whenever }n\le 2d+b.$$


Take $b=d$. At order $3d$ the graph needs at least four units of shortfall. At order $3d-1$ it needs at least seven. The shortfall can be distributed arbitrarily. For example, at order $3d-1$, three vertices with indegrees $d-3,d-2,d-1$ and all remaining indegrees at least $d$ force a triangle. The theorem concerns the total across all vertices. The earlier separate two-Seymour-vertices checkpoint already rules out a single exceptional vertex of arbitrary shortfall via Dara.two_low. The single-exception corollaries included here are weaker for that purpose.

The same argument applies to the exact second neighborhood $N^{++}(v)$, consisting of vertices at directed distance exactly two from $v$. Write $N^+(v)$ for the successors. [Triangle.seven_exact](weight/Improved.lean) shows that for every positive integer $c$,

$$2\sum_v \max\big(0,c+|N^{++}(v)|-|N^+(v)|\big)\ \ge\ 7c.$$

Using the upper bound $|N^{++}(v)|\le n-1-\deg^+(v)-\deg^-(v)$ and setting $c=2d+b+1-n$ gives the indegree inequality.

### Why the same weights can handle many targets

1. [Residual](Tiers/Residual.lean) uses the arc-weight form of the second-neighborhood theorem to select a nonempty set $T$. Any attainable test nonnegative throughout $T$ vanishes there. [FiniteDual](weight/FiniteDual.lean) uses integer Fourier–Motzkin elimination to find a strictly positive weighting of the rows in $T$ giving every member of a prescribed finite test family nonpositive weighted sum. [Eliminate](weight/Eliminate.lean) lifts a solution by scaling all weights together and adding mass at one row. [Slope](weight/Slope.lean) compares ratios by cross multiplication.
2. For each $D\subseteq T$ whose vertices all send to one target, let $E(D)$ consist of vertices of $T\setminus D$ sending to at least one member of $D$. That target may be anywhere in the graph. [Expansion](weight/Expansion.lean) obtains one weighting $q$ such that $q(D)\le q(E(D))$ for **every** such set. Here $q(A)$ denotes the sum of its vertex weights. This result holds for all nonempty orientations. [Interior](weight/Interior.lean) ensures every selected vertex has a successor in $T$ when there are no sinks.
3. Now assume there are no directed triangles. For $x\in T$ let $I_x,O_x$ be its predecessors and successors in $T$. Apply expansion to $\{x\}$ and then to $I_x$. The sets $\{x\}, I_x, E(I_x), O_x$ are disjoint, and the first three each weigh at least $q(x)$. Thus [Third](weight/Third.lean) gives $3q(x)+q(O_x)\le q(T)$. For any target $z$, the predecessors in $T$ weigh at most the vertices in $T$ at directed distance two from $z$ in the reverse graph. Summing over $z$ gives the [weighted comparison of the first and second neighborhoods](weight/Spread.lean).
4. Choose an integer assignment of minimum total weight for this fixed support. If $q(x)>2q(O_x)$, then decreasing $q(x)$ by one preserves all expansion inequalities. Indeed, only tests with $x\in E(D)$ could get worse. Remove $O_x$ from $D$. The smaller set loses at most $q(O_x)$ in weight, and its entering set loses $x$ while gaining at most $q(O_x)$. The original inequality therefore has at least one unit to spare. [Decrease](weight/Decrease.lean) and [Minimum](weight/Minimum.lean) give $q(x)\le 2q(O_x)$ and hence $7q(x)\le 2q(T)$.
5. The weighted sum of $c+|N^{++}(v)|-|N^+(v)|$ is at least $cq(T)$. Discard negative summands and use the upper bound on every weight. This proves the exact second-neighborhood inequality. See [Improved](weight/Improved.lean) and the [Lean statements and audit](weight/proof-audit.txt).

[The independent tests](weight/stress.py) use exact integers. They include all orientations through order five, all 780 triangle-free examples with no sink among them, and six-vertex examples showing that the $2/7$ cap can be attained by weights satisfying both the expansion and successor inequalities. The second example also has another assignment capped at $1/4$. The tests do not establish the best achievable cap. See [stress.txt](weight/stress.txt).

## A structural reduction of the conjecture

[Triangle.TriangleCase](Triangle.lean) asks whether every nonempty finite oriented graph with minimum outdegree at least a third of its order has a directed triangle. An oriented graph has no loops or opposite pairs of arcs. Compare [Grzesik, Jaworska and Kuc, Conjecture 1.1, page 1](https://arxiv.org/pdf/2611.22909#page=1) with the cycle length bound set to three. Any directed two-cycle already meets that bound.

[Triangle.triangle_iff_frontier](Descent.lean) proves that it suffices to settle the following class. If the original claim is false, there is a triangle-free example in the class.

* All outdegrees equal an integer $d\ge 2$, and the order $n$ is $3d$ or $3d-1$.
* Every nonempty proper vertex set $X$ has a vertex sending to fewer than $|X|/3$ vertices in $X$. The graph is strongly connected. At order $3d-1$, every pair of distinct vertices has a common predecessor.
* One of the following two alternatives holds. The stated restrictions are necessary conditions on a smallest counterexample after excess arcs have been removed.

| Order | A vertex has indegree at most | Otherwise |
| --- | --- | --- |
| $3d$ | $d-2$ | Among vertices of indegree $d-1$ there is a prime pattern of size at least eight. |
| $3d-1$ | $d-3$ | Among vertices of indegree $d-2$ there is a prime pattern of size at least eight. |

The numerical indegree bounds are interpreted in the integers. For instance $d-3$ cannot be attained when $d=2$. See the exact definitions of [Alternatives and PrimePattern](Descent/Remaining.lean), [Frontier](Descent.lean) and their [printed types](audit.txt). The equivalence retains the low-indegree alternative. Disproving the possibility of a prime pattern by itself would leave that alternative unresolved.

### What is required of a prime pattern

Let $S$ denote these at least eight vertices. All the conditions below concern the graph induced by $S$.

* There is no proper subset of size at least two whose members have identical incoming and outgoing relations with every vertex outside it in $S$. Such a subset would be a homogeneous set, also called a module.
* There is a transitive triple. Every arc lies on a directed four-cycle. Every pair of nonadjacent distinct vertices has two-step paths in both directions, and every vertex has a predecessor.
* Some vertex has two nonadjacent successors. Some vertex has two nonadjacent predecessors. The two vertices can be different.
* One assignment of strictly positive integer weights works simultaneously at all vertices. At each vertex, the total weight of its predecessors is at least the total weight of its nonneighbors other than itself.

[Triangle.triangle_or_smaller](Descent/Remaining.lean) is useful without assuming a smallest counterexample or equal outdegrees. Suppose $n\le 3d$, all outdegrees are at least $d$ and all indegrees are at least $n-2d-1$. Suppose also that the set of vertices with outdegree $d$ and indegree $n-2d-1$ contains no such pattern. Then there is a triangle or a **proper nonempty induced subgraph** still meeting the original one-third outdegree bound. The indegree bound and the exclusion of a prime pattern have not been shown to descend.

### Proof of the reduction

1. [Arcs](Tiers/Arcs.lean) implements the integer case of the arc-weight test in Corollary 5.1(iii) of [OpenAI's paper on Seymour's second-neighborhood conjecture](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026/paper.pdf), which credits Seacrest for the equivalence. Each arc is lifted to an initial segment of copies of its target, with a length depending on the tail. The verified unweighted theorem applies to the lifted graph.
2. [The residual-set proof](Tiers/Residual.lean) gives a nonempty set of rows on which nonnegative scores from these tests vanish. A column indexed by a target has entry $+1$ at a row sending to the target, $-1$ at a nonneighbor other than the target, and zero otherwise. The [minimum-order argument](Descent/Minimal.lean) and [active rows](Descent/Active.lean) handle both possible orders. In particular, when two selected rows share a successor they have a simultaneous zero in some column.
3. [Relative dependence](Descent/Relative.lean), [elimination](Descent/Lift.lean) and [positive weights](Descent/Positive.lean) give a positive integer weight on **every** selected row so that every column has weighted sum zero. If the support were smaller, use tests vanishing there to get a new dependence. Clearing one restriction at a time may create negative old coefficients. A sufficiently large multiple of the old positive dependence repairs them.
4. [Project the rows](Descent/Project.lean) to any partition with uniform adjacency between distinct groups. Each group may be arbitrarily large. Apply the weighted theorem in reverse within each group. [The resulting inequalities](Descent/Mass.lean) imply the last weight condition above on the graph of groups.
5. Suppose there are at least two groups and every successor set of groups is a tournament, or every predecessor set is. [The path argument](Local/Side.lean) gives both directions. The [degree and shift identities](Descent/Shift.lean) give $3k+1$ groups with $k$ predecessors and $k$ successors each. Their inequalities now sum to equality, and [propagation](Descent/Weights.lean) gives equal group weights.
6. [Zero separation](Descent/Separate.lean) and [shared successors](Descent/Pair.lean) imply that the groups sending to a target are pairwise adjacent. [Assign each target a terminal group](Descent/Slot.lean). Only this group can have a partial set of zeros. Its successors are all zero and the other groups have no zeros.
7. [Double counting](Descent/Census.lean) and [maximization](Descent/Capacity.lean) give a terminal index and a positive integer $B$. At most $3B$ vertices have this index. Among them, those receiving from that terminal group form a nonempty set $X$. Each of its vertices has at most $d-B$ possible successors outside $X$. The proof that $X$ is proper and satisfies the desired threshold is in [Smaller](Descent/Smaller.lean).
8. Take a [minimum nontrivial quotient](Descent/Module.lean). Its representatives form an induced prime graph. The descent excludes either local tournament condition. [Skeleton](Descent/Skeleton.lean) forces a transitive triple by following predecessor weights around a four-cycle. The [seven-vertex classification](Descent/Patterns.lean) leaves a [weight violation or a proper module](Descent/Other.lean), or a locally complete cycle power. [All cases are excluded](Descent/Eight.lean).
9. [Descent.lean](Descent.lean) trims excess arcs, then inducts on the number of vertices if a smaller induced set still meets the threshold. This establishes the equivalence for arbitrary finite nonempty orientations.

## Replay

For the combined project see [the current instructions](README.md).
