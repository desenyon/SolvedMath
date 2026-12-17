# A single-successor pair requires five vertices on each side

Private Lean research checkpoint, 17 December 2026. **The unrestricted Caccetta–Häggkvist triangle problem remains open in this work.** This is a verification guide for partial results. There is no paper or priority claim.

## What the new bound means

[Triangle.TriangleCase](Triangle.lean) asks whether minimum outdegree at least one third of the order of a nonempty oriented graph forces a directed triangle. This is the length-three case of [Grzesik, Jaworska and Kuc, Conjecture 1.1 on page 1](https://arxiv.org/pdf/2611.22909#page=1). Loops and opposite pairs already give shorter cycles in general digraphs. The original condition concerns outdegrees alone.

Write $O_i,I_i$ for the successors and predecessors of $i$, and $p(D)$ for the weight of $D$. With adjacency matrix $A$, identity $I$ and all-ones matrix $J$, let $M=3A+I-J$. The [weighted reduction](weighted.md) shows that a failure of the conjecture would give a triangle-free oriented graph with positive integer weights $p$ and $Mp>0$. Choose one of minimum order and, among those, with as many arcs as possible. The structure `Packed` records that choice. The [earlier score comparison](local-bounds.md) uses [OpenAI's second-neighborhood theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/173.md).

Suppose $x$ has the sole successor $y$. Then $x$ is the only predecessor of $y$, and the other vertices partition into $L=I_x$ and $U=O_y$. The following hold at **every order** under this choice of graph.

* [Single.five_out, Single.five_in and Single.twelve](cross/ExcludeTip.lean) give $|U|\ge5$, $|L|\ge5$ and hence at least twelve vertices.
* [Single.fork and Single.reverse_fork](cross/Internal.lean) give a vertex of $U$ with at least two predecessors in $U$, and a vertex of $L$ with at least two successors in $L$.
* [Packed.through_eleven](cross/CrossLimits.lean) and its reverse give minimum outdegree and indegree at least two through order eleven.

The [previous theorem](ten.md) covers **all** triangle-free oriented graphs through order ten with arbitrary positive integer vertex weights. The new argument excludes a branch at every order. It leaves the case of order eleven with both minimum degrees at least two, and infinitely many larger orders. [Triangle.Strict.triangle_iff_cross](cross/Combined.lean) preserves the equivalence to the original conjecture.

## Growth toward a target

Choose the [level vectors](strict/Levels.lean) with $Mp=M^Tq=a\mathbf{1}$, $a>0$, and common total $W$. Put $T=p(L)$, $Z=p(U)$, $r=W+a-3p_x-T$ and $s=3T+Z-W-a$. The [side identities](sides/Sides.lean) and [side gap](cross/Footprint.lean) give
$$
r=s+4a,\qquad 0\le s<r\le Z<T,\qquad 5(T-Z)=2s+a.
$$

[Backward](cross/Backward.lean) applies the forward weight inequality to complements of successive reverse reachable sets. For a nonempty target $D$ disjoint from deleted vertices $B$, let $D_n$ consist of the vertices that can reach $D$ in at most $n$ steps while avoiding $B$. As long as $D_n\cup B\ne V$,
$$
3^n(p(D)+a-2p(B))\le2^n(p(D_n)+a-2p(B)).
$$
Here the weights are the original forward weights $p$. Use $B=\{x\}$ and $D=\{y\}\cup U$. Put $C_n=L\cap D_n$. [Single.all_targets](cross/Depth.lean) gives
$$
(3^n-2^n)r\le 2^n p(C_n)\quad\text{if }C_n\ne L.
$$
[Single.reaches](cross/Depth.lean) proves $C_n=L$ whenever the left side is at least $2^nT$. Continuing to apply the growth inequality after saturation would be invalid.

## Why two internal predecessors are necessary

For $D\subseteq U$ let $F_D$ be the sources in $L$ sending to some element of $D$, and $G_D$ the union of $L\setminus O_v$ over $v\in D$. Denote $p(L\setminus O_v)$ by $g_v$. [TwoSteps](cross/TwoSteps.lean) proves that $G_D$ is exactly the set in $L$ reaching $D$ in at most two steps without $x$. Triangle-freeness gives one direction. In the other direction maximality supplies a two-step path for a missing pair. In particular $C_1=F_U$ and $C_2=G_U$.

We have $2p(F_U)\ge r$ and $4p(G_U)\ge4r+s$. For the second bound, the unsaturated case follows at depth two, and the saturated case uses the side gap. If a source points to a non-sink of $U$, both that target and a successor of the target miss the source. The union of the sets missed by internal sinks has weight at most $s/3$ by the [sink budget](sides/ManyTargets.lean). [Counting with multiplicity](cross/Missed.lean) now gives
$$
12\sum_{v\in U}g_v\ge17s+72a.
$$
Sum the [local identities](sides/SinkCost.lean) $3g_v=s-Z+p_v+3p(O_v\cap U)$. Since $|U|\ge4$ from the [earlier proof](eight.md), the [weighted average of internal indegrees](cross/Internal.lean) is strictly greater than one.

## Excluding four vertices on one side

[FourTip](cross/FourTip.lean) combines the two predecessors with the previous result on targets outside the sink cover. At order four on $U$, we may label the vertices $u,v,w,z$ with $u\to w$, $v\to w$, $w\to z$. Only $u\to v$ is optional. This restriction is independent of the order of $L$.

[TipBudget](cross/TipBudget.lean) uses $z$ as a sink. For $D\subseteq U$ put $J_D=F_U\cup G_D$ and $B_D=F_U\setminus F_D$. [JointSets](cross/JointSets.lean) gives
$$
4r+s\le4p(J_D)+6p(B_D).
$$
If $J_D\ne L$, every predecessor in $L$ of a source in $F_D$ must be missed by one of its targets. The [two-layer bound](sides/TwoLayers.lean) then gives $r+3p(F_D)\le2p(J_D)$. If $J_D=L$, the side gap suffices.

Without the optional edge, the first two levels, the sink bound and the four local identities force $104a+s\le0$. With the edge, use the joint bounds for $\{v\},\{u,z\},\{u,v,w\}$ with coefficients $3,1,2$. [Incidence](cross/Incidence.lean) checks the pointwise inequality for every pattern of four outgoing and four missing incoming edges at one vertex of $L$ by ordinary kernel reduction. [ExcludeTip](cross/ExcludeTip.lean) sums it over all of $L$ and deduces $124a+15p_u+3p_z\le0$. Both conclusions contradict positivity. The two displayed remainders are also checked by an [independent arithmetic script](cross/check_cross.py). No external optimizer enters the proof.

## An obstruction to retaining one target

Here is a further restriction when $U$ has five vertices. A [SplitCycle](cross/SplitCycle.lean) has the directed cycle $u\to w\to v\to z\to u$ and a fifth vertex $t$ with $w\to t$, $t\to v$, $t\to z$. The cycle has been enlarged by replacing one vertex with two in order. [Single.no_split](cross/ExcludeSplit.lean) excludes this diagram for any order of $L$. The result applies to the reversed graph as well. It does not exhaust the five-vertex cases.

[Pruning](cross/Pruning.lean) works at arbitrary order. Fix $t\in U$, $D=U\setminus\{t\}$, $Y=F_D$ and $e=p(Y)$. Retain $t$ and $L\setminus Y$, keeping their weights. For a retained vertex in $L$ the only successors lost are in $Y$ or at $x$. Thus the surplus in the smaller graph is at least $r-p_t-2e$. At $t$ the surplus is at least $2T-3g_t-2e$. This induced graph is nonempty and proper, so at least one lower bound is nonpositive. Applying the boundary estimate just to $L\setminus Y$ also gives $r\le3p_t+2e$, including when that set is empty by the side gap.

For the split cycle put $m=g_u+g_v+g_w+g_z$ and $b=4p(J_D)+6p(B_D)$. Every source to $D$ is missed by at least two vertices of $D$. A source to $t$ is missed by $v$ and $z$. [SplitCost](cross/SplitCost.lean) counts these incidences and gives
$$
3b+10e\le15m,\qquad 6b+24e\le24m+12g_z.
$$
Use $b\ge4r+s$, the local identities, the side gap and the boundary estimate. The first bound gives $5(r-p_t-2e)\ge68a$. The second gives $5(2T-3g_t-2e)\ge126a+7p_u+p_t+4p_v+19p_w$. Both are positive, contradicting minimality. The [independent check](cross/check_split.py) verifies the integer combinations and every locally allowed ternary pattern. It labels $(u,t,v,w,z)$ by $(0,1,2,3,4)$.

## Replay

For the combined project see [the current instructions](README.md).
