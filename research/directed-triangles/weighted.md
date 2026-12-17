# A weighted reduction for directed triangles

Private Lean research checkpoint, 17 December 2026. **The Caccetta–Häggkvist conjecture is still open in this work.** This package proves a reduction, necessary conditions and a restricted theorem. It contains no paper or priority claim.

## Statement and scope

For a nonempty finite oriented graph write $O_v$ for the successors of $v$, $I_v$ for its predecessors and $N_v$ for all other vertices except $v$. There are no loops or opposite arcs. [Triangle.TriangleCase](Triangle.lean) asks if minimum outdegree at least one third of the number of vertices forces a directed triangle. This is the length-three case of [Grzesik, Jaworska and Kuc, Conjecture 1.1, page 1](https://arxiv.org/pdf/2611.22909#page=1). A loopless digraph with an opposite pair already has a cycle of length at most three.

For integer weights $p$, write $p(S)=\sum_{x\in S}p_x$ and $W=p(V)$. Let $M=3A+I-J$ for the adjacency matrix $A$ with rows indexed by tails, the identity $I$ and the all-ones matrix $J$. Thus $(Mp)_v=3p(O_v)+p_v-W$. Strict feasibility means that $p$ and $Mp$ are both strictly positive in every coordinate.

The [final equivalence](strict/FinalForm.lean) is `Triangle.Strict.triangle_iff_final`. If the original conjecture fails, there is a triangle-free orientation satisfying all of the following conditions simultaneously.

* It has at least eight vertices and is strongly connected. There is no proper group of two or more vertices with identical relations in both directions to all outsiders.
* Every arc lies on a directed four-cycle. Every pair of distinct nonadjacent vertices has two-step paths in both directions. The graph contains a transitive triple. At some vertex two successors are nonadjacent, and at some vertex two predecessors are nonadjacent.
* Each of $M$ and its transpose has the following property on **signed** integer vectors. If its product with $w$ is coordinatewise nonnegative, so is $w$. For each coordinate $i$ each matrix has a nonnegative integer input with positive output at $i$ and zero output elsewhere.
* There are two positive integer weight assignments $p,q$ of equal total weight, and a positive integer $a$, such that
$$
3p(O_v)+p_v=W+a=3q(I_v)+q_v\qquad\text{for all }v.
$$
* Let $D=\sum_v\max(0,q_v-p_v)$. Equal totals make $D$ half the sum of absolute differences. Then **$D>a$**. If $D-a<\min_v p_v$, every vertex satisfies
$$
\max(0,q_v-p_v)\le (|I_v|+1)(D-a).
$$
If $D-a<\min_v q_v$, the same bound holds with $p,q$ interchanged and $I_v$ replaced by $O_v$.

[Candidate](strict/Reduction.lean), [FinalClass](strict/FinalForm.lean), [Separated](strict/Reduction.lean) and their [printed Lean declarations](strict/proof-audit.txt) give the exact quantifiers. The smaller graph is selected by minimum **weighted** order and then maximum arc count. It can differ from an order-minimal unweighted counterexample. The new conditions do not require an indegree bound. They do not rule out the entire class.

[Triangle.Strict.small_infeasible](strict/FinalForm.lean) proves the following restricted result. For **every** triangle-free orientation on one to seven vertices and every positive integer weighting, there is a vertex with $3p(O_v)\le W-p_v$. There is no restriction on the total weight.

## Proof guide

1. [Threshold](strict/Threshold.lean), [Circle](strict/Circle.lean) and [Realize](strict/Realize.lean) prove the exact equivalence with strict weighted feasibility. Unit weights give the forward direction. For the reverse, replace a vertex of weight $k$ by $3k$ vertices on a circle with forward steps $1,\ldots,k-1$ and all cross arcs prescribed by the original graph. A vertex over $v$ now has $3p(O_v)+p_v-1\ge W$ successors among $3W$ vertices. A triangle entirely in a circle cannot close, a triangle meeting two circles needs an opposite pair, and one meeting three projects to a triangle.
2. [Least](strict/Least.lean) follows the minimum-order argument in [Wu and Peng, “An inverse and a contraction test”](https://github.com/zxcipo753/caccetta-haggkvist-farkas-bound-033793/blob/a5dce16ae724712e7fb01d1358c1cdc8ddffc559/main.tex#L837-L928). Move along a signed direction with nonnegative image until a first weight vanishes. A negative coordinate would give a smaller example. We maximize arcs at fixed order to obtain the two-step paths. Wu and Peng minimize arcs for their separate arc-deletion test, which is not used here.
3. [Response](strict/Response.lean) solves each system with one row removed by integer elimination. The signed-vector property rules out a null vector and transfers to the transpose by summing products. [Levels](strict/Levels.lean) adds scaled responses to equalize the outputs, then rescales the two sides to the same surplus. The totals agree by double counting.
4. [Paths](strict/Paths.lean) tests a difference of unit vectors. For $j\to v$ some predecessor of $j$ cannot send to $v$. Maximality now supplies the four-cycle. [Indivisible](strict/Indivisible.lean) concentrates a homogeneous group's weight at a vertex with nonpositive internal score. [Forks](strict/Forks.lean) uses the earlier classification of local tournaments to exclude either local completeness condition.
5. [Contrast](strict/Contrast.lean) relates $Mp$ and $M^Tp$ to the score $s_v=p(O_v)-p(N_v)$. In fact $3s_v=2(Mp)_v+(M^Tp)_v$. The two level equations imply $s_v\ge a-D$. [OpenAI family 173](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/173.md) through [the integer target tests](Tiers/Tests.lean) gives a nonpositive score somewhere. Thus $D\ge a$.
6. [Discount](strict/Discount.lean) and [Separation](strict/Separation.lean) sharpen this. Write $s=D-a$ and $n=|I_j|+1$. If every $p_v>s$ but $q_j-p_j>ns$, multiply all $p$ weights by $n$ and subtract $ns+1$ on $I_j$. This keeps weights nonnegative. Every successor of $j$ gains at least $ns+1$ in score since no such vertex sends to $I_j$ and at least one predecessor is neutral. At $j$ the score is unaffected by the subtraction. At other vertices the contribution from coordinate $j$ in the initial estimate pays for the possible loss of $(n-1)(ns+1)$. All scores become positive, impossible. If $D=a$, the local bounds force every positive difference to vanish, contradicting $a>0$.
7. [Density](strict/Density.lean) and [Shortcut](strict/Shortcut.lean) force a transitive triple. If none exists, the underlying graph is triangle-free. Its weighted edge count $E$ is at most $W^2/4$ by the maximum-weight-neighborhood proof of Mantel's bound. For each $x$ choose $x\to y$. Then $O_y\subseteq N_x$ and $p_y\le p(O_x)$. The strict threshold at $x$ and $y$ implies $W+3p(I_x)<7p(O_x)$. Multiply by $p_x$ and sum to obtain $W^2<4E$.
8. [Three](strict/Three.lean) shows that among any three independent vertices two must have a common predecessor. [Classify](strict/Classify.lean), [Small](strict/Small.lean) and [Size](strict/Size.lean) adapt the earlier seven-vertex classification using only the paths, four-cycles, a transitive triple, primeness, a fork and this new triple test. These steps do not assume the previous prime pattern's weight inequality.

## Replay

For the combined project see [the current instructions](README.md).
