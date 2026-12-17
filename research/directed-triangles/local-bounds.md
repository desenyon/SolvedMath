# Local bounds for the directed triangle problem

Private Lean research checkpoint, 17 December 2026. **The unrestricted Caccetta–Häggkvist triangle problem remains unresolved here.** This archive records necessary conditions, an equivalence and independent diagnostics. No paper or priority claim accompanies it.

[Triangle.TriangleCase](Triangle.lean) asks whether a nonempty finite oriented graph of minimum outdegree at least one third of its order has a directed triangle. This is the length-three case of [Grzesik, Jaworska and Kuc, Conjecture 1.1, page 1](https://arxiv.org/pdf/2611.22909#page=1). Loops or opposite pairs already give shorter cycles in the general directed formulation. There is no lower bound on indegree in the input.

The main new result is [Triangle.Strict.triangle_iff_narrow](bounds/Narrow.lean). It reduces this question to excluding a triangle-free member of a smaller test class. Excluding the entire class is the outstanding step.

## Which graph the bounds apply to

Use the [previous reduction](weighted.md). Write $O_x,I_x,N_x$ for the successors, predecessors and non-neighbors of $x$, all excluding $x$. Put $M=3A+I-J$, with tails indexing the rows of $A$, identity $I$ and all-ones matrix $J$. A weighted obstruction is a triangle-free oriented graph with a strictly positive integer vector $w$ such that $Mw>0$ coordinatewise. First minimize the number of vertices of such a graph and then maximize its arcs. Every result below holds for that choice. The reduction does not transfer the conclusions to an arbitrary unweighted counterexample.

The earlier construction gives positive integer vectors $p,q$ with common total $W$ and $Mp=M^Tq=a\mathbf{1}$ for a positive integer $a$. Put $D=\sum_j\max(0,q_j-p_j)$. Equivalently, $2D$ is their total absolute difference. All conditions below hold again after reversing arcs and interchanging $p$ and $q$.

## Local bounds and concentration

[Boundary](bounds/Boundary.lean) allows any nonnegative integer weights $w$, including zero coordinates. Write $L=\sum_i w_i$, $t=Mw$ and $w(S)=\sum_{i\in S} w_i$. If $S$ is a nonempty proper subset with all successors in $S\cup B$, there is a $y\in S$ with
$$
L+t_y\le w(S)+3w(B).
$$
Apply minimum order on the positive support in $S$ and then restore the zeros. For $S=O_x$, absence of triangles permits $B=N_x$. In particular
$$
9p(N_x)\ge 2(W+a)+p_x.
$$
[Concentration](bounds/Concentration.lean) multiplies the corresponding inequality by $w_x$ and sums. Counting the same weighted edges by tails and heads gives, for any integer $b\le\min t$,
$$
4\sum_x w_x^2+5\sum_x w_xt_x+3Lb\le L^2.
$$
For $w=p$ this says $4\sum_x p_x^2+8aW\le W^2$.

[Neutrals](bounds/Neutrals.lean) proves every vertex has at least two non-neighbors. If $N_x=\{z\}$, private neighbors force $N_z=\{x\}$ and $O_z=I_x$. The two level equations give $2(p_x+p_z)=W-2a$, whereas the two local bounds imply $2(p_x+p_z)\ge W+a$.

## Simultaneous changes of weight

[Joint](bounds/Joint.lean) uses [OpenAI family 173](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/173.md) via the [weighted score tests](Tiers/Tests.lean). For every nonnegative integer input at least one score $w(O_v)-w(N_v)$ is nonpositive. Replace $p_i$ by $mp_i-\sum_{j\in O_i}b_j$. The change to the scaled score at $v$ is $-\sum_j b_jd_{jv}$ where
$$
d_{jv}=|I_j\cap O_v|-|I_j\cap N_v|.
$$
For $j\to v$, the first term vanishes and the second is at least one. At $v=j$ both vanish. For other vertices the proof retains the signed difference. Write $r_j=\max(0,q_j-p_j)$. For nonnegative integers $m,b_j$ with $3b_j\le 2mr_j$ and $b_j(1+d_{jv})\le mr_j$ whenever $v\ne j$ and $j\not\to v$, one obtains
$$
\sum_j b_j\le m(D-a)
$$
provided all replacement weights are nonnegative. [Budget](bounds/Budget.lean) removes that last proviso when $m>0$ and $D-a<\min_i p_i$, by integer rescaling.

[Gap](bounds/Gap.lean) gives an unconditional consequence. If $K\ge3$ bounds $1+d_{jv}$ whenever $r_j>0$, $v\ne j$ and $j\not\to v$, then $Ka\le (K-1)D$. Use $b_j=r_j$ and $m=K$ in the small-gap case. Otherwise $2p_i\ge a$ for all $i$ suffices. Since the order $n$ is at least eight and every vertex has a successor and two non-neighbors, $K=n-3$ works. Thus
$$
(n-3)a\le(n-4)D.
$$

## Vertices of outdegree one

* [Single](bounds/Single.lean) proves that if $O_x=\{y\}$ then $I_y=\{x\}$ and $O_y=N_x$. The reverse implication for the two singleton sets follows by arc reversal.
* [FourSet](bounds/FourSet.lean) tests the negative indicator of any four vertices. Some pair must have a common predecessor. Two distinct single-successor arcs would have disjoint endpoints. Their heads cannot share a predecessor with any other endpoint. If both tails had a common predecessor, it and the two heads would be an independent triple without a common predecessor for any pair. The earlier three-column test rules this out. Thus at most one vertex has outdegree one.
* [Residual](bounds/Residual.lean) shows that deleting $x,y$ leaves a strongly connected graph. A nonempty proper closed set in the remainder would receive every edge from the rest of that remainder, by the two-step path condition. Private successors then force the whole set to send to $x$. The set would be homogeneous, so it would be a singleton, creating a forbidden second single-successor arc.
* [PairWeights](bounds/PairWeights.lean) proves $W+4a\le7p_x$, $20p_x+22a\le5W$ and $5W+14a\le20p_y$. Reversing the argument gives $5(q_x-p_x)\ge9a$ and $5(p_y-q_y)\ge9a$. Hence $5D\ge9a$ in this branch.

## Auxiliary finite checks

[diagnostics.py](bounds/diagnostics.py) tests 6,561 weight assignments on one eight-vertex graph. A separate search examines the single-successor branch at orders 8, 9 and 10. In the residual graph every nonadjacent pair still has two-step paths both ways. Such a path between residual vertices cannot pass through $x$ or $y$. The residual graph is strongly connected. A shortest directed cycle has length at least four. Its first and third vertices are nonadjacent, so a reverse two-step path gives a directed four-cycle. The generator fixes this cycle, orders remaining vertices by their relations to it and prunes incomplete paths. It assigns the other vertices to $N_x$ or $I_x$ and tests degree, path, square and four-set conditions.

| Total order | Generated residual graphs | Extensions | After path, square and non-neighbor checks | After four-set test in both directions |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 58 | 110 | 62 | 14 |
| 9 | 581 | 4,912 | 1,572 | 72 |
| 10 | 8,548 | 232,286 | 40,322 | 2,402 |

These counts include repeated labelings. For each of the 2,488 survivors, integer elimination found and directly verified a vector $w$ with a negative entry but $Mw$ a strictly positive constant vector. This violates the order test from the earlier reduction. [The output](bounds/diagnostics.txt) includes an example at each order. No Lean proof relies on the generator, its coverage or these computations. At orders nine and ten that search leaves open the branch with no single-successor pair. It says nothing about larger orders.

A second diagnostic at order eight drops the single-successor assumption. It generates 8,548 anchored graphs and leaves 42 after the non-neighbor, square, single-successor count and four-set tests. All 42 have an outdegree-one vertex. A backtracking isomorphism test gives two classes. The output lists a small signed vector with nonnegative image for each representative. The Lean lower bound on the order of a smallest weighted obstruction is still **eight**. No exhaustive classification at order eight has been formalized.

## Replay

For the combined project see [the current instructions](README.md).
