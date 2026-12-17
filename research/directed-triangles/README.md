# A single successor requires at least fourteen vertices

Private Lean 4.34.1 research checkpoint, 17 December 2026. **The unrestricted Caccetta–Häggkvist triangle conjecture remains unresolved here.** This guide documents a restricted result. It is not a paper and makes no priority claim.

## Exact statement

[Triangle.TriangleCase](Triangle.lean) is the length-three case of [Grzesik, Jaworska and Kuc, Conjecture 1.1 on page 1](https://arxiv.org/pdf/2611.22909#page=1). Every nonempty finite oriented graph with minimum outdegree at least one third of its order should have a directed triangle. In a general digraph a loop or an opposite pair already gives a shorter cycle. No minimum indegree assumption occurs in the input.

For the [weighted reduction](weighted.md), write $O_v,I_v$ for the successors and predecessors of $v$, and $w(S)=\sum_{i\in S}w_i$. A weighted obstruction is a triangle-free orientation with positive integer vertex weights satisfying $3w(O_i)+w_i>w(V)$ at every vertex. The reduction would turn a failure of the original conjecture into such an obstruction. Choose a weighted obstruction of minimum order, then maximize the number of arcs among those. This is the hypothesis Packed. The conclusions concern this choice. The extremal reduction can change the graph.

Suppose $x$ has a single successor $y$. Then $x$ is the only predecessor of $y$, and $L=I_x$ and $U=O_y$ partition the remaining vertices. The following statements are proved in [SixSide](side/SixSide.lean).

* Single.not_five excludes $|U|=5$ with no bound on $|L|$.
* Single.six_out and Single.six_in give $|U|\ge6$ and $|L|\ge6$. Single.fourteen then gives $|V|\ge14$.
* Packed.through_thirteen gives at least two successors through order thirteen. Arc reversal gives at least two predecessors as well.

[Triangle.Strict.triangle_iff_side](side/Successors.lean) incorporates the new restrictions in both directions into the reduction. The previous [weighted theorem through order ten](ten.md) is the last bound for all graphs. Order eleven with both minimum degrees at least two remains open in this work. The [earlier four-vertex argument](cross.md), [replacement method](merge.md) and [score comparison](strict/Contrast.lean) developed from [OpenAI's second-neighborhood result](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/173.md) are included.

## From the graph to integer inequalities

The positive level weights $p,q$ have equal total $W$ and common gain $a>0$, with $3p(O_i)+p_i=3q(I_i)+q_i=W+a$. Put $T=p(L)$, $Z=p(U)$, $s=3T+Z-W-a$ and $r=W+a-3p_x-T=s+4a$. In particular $s\ge0$.

Label the five vertices of $U$ by $0,1,2,3,4$. For a vertex in $L$ let $C$ be its targets in $U$ and $H$ the members of $U$ sending to it. The two sets are disjoint, and there is no edge from $C$ to $H$. Thus a vertex has one of $3^5$ possible incidence patterns before applying the triangle constraint. [Chart](side/Chart.lean) reads the pattern of each actual vertex. [Columns](side/Columns.lean) describes the linear forms. [Evaluation](side/Evaluation.lean) sums over all of $L$, with coefficient for a pattern multiplied by the weight of the vertex. This does not impose a bound on the number of occurrences of any pattern.

Write $F_D$ for the vertices of $L$ with $C$ meeting $D\subseteq U$, $F=F_U$, and $G_D$ for those with $D$ not contained in $H$. Put $g_i=p(G_{\{i\}})$. [Constraints](side/Constraints.lean) justifies the rows used in the proof.

* Both signs of the equalities $5(T-Z)=2s+a$ and $3g_i=s-Z+p_i+3p(O_i\cap U)$ are available.
* The joint cost gives $4r+s\le4p(F\cup G_D)+6p(F\setminus F_D)$.
* The boundary estimate gives $r\le3p(D)+2p(F_{U\setminus D})$.
* For a singleton target $i$, $r+3p(F_{\{i\}})\le2g_i+3p(U\setminus(\{i\}\cup I_i))$. The proof discards a nonnegative term and works for every target. The certificates use this row only at internal sinks.

## The additional branch

Seventy-six diagrams need only one nonnegative linear combination of the base inequalities. The other six use [Branch](side/Branch.lean). Choose one or two allowed target sets and let $D$ be their union. Retain in $S\subseteq L$ those vertices whose whole target set $C$ lies in at least one allowed set. Let $c$ be the larger of the allowed weights and $R$ the vertices **in S** that receive from every member of $D$. The [compression lemma](merge/Compression.lean) gives
$$
3p(R)\le p(S)\quad\text{or}\quad r\le c+2p(L\setminus S).
$$
When the larger weight is unknown, both choices are proved. The restriction to $S$ in the first alternative is essential.

There are 14 such branch nodes and 97 leaves. Each leaf adds integer multiples of the inequalities, with the right sides moved to the left. The kernel checks that the result has a strictly positive coefficient at $a$ and nonnegative coefficients at $s$, all five vertex weights and every admissible incidence pattern. Its value is therefore both positive and nonpositive. See the [first group](side/Group00.lean) and the [audit of all 82 rejections](side/proof-audit.txt).

## Why these diagrams suffice

[LabelFive](side/LabelFive.lean) takes an internal fork from [Single.fork](cross/Internal.lean). Put its two tails at labels 0 and 1 and its head at 2. Order the tails and the remaining two vertices separately so that any edge within either pair goes forward. The two forward edges are optional, and six other pairs each have three states. This leaves $2^2\cdot3^6=2916$ labelings.

[Admissible](side/Admissible.lean) excludes directed triangles. If there is an internal sink, two distinct non-sinks must avoid sending to every sink, by [Single.two_away](cross/FourTip.lean). The arithmetic enumeration counts 1,348 failures from triangles and 1,234 more from that sink condition. For the remaining 334 labelings, [Atlas](side/Atlas.lean) and [Catalog](side/Catalog.lean) check coverage on twelve pages. Each proposed permutation is checked for surjectivity and equality of all oriented edges with the claimed diagram. The proof does not require uniqueness of a representative. A separate Python enumeration checks all 59,049 orientations before labeling and verifies the exact orbit count independently.

## Reproduction

Use Lean 4.34.1, Git, Bash, GNU coreutils and Python 3.11 or newer. From the extracted project with access to the pinned dependencies and cache, run

```sh
sha256sum --check --quiet SHA256SUMS
lake exe cache get $(grep -rh '^import Mathlib' OAI Triangle ExceptionCase Independent Adjacent Tiers Seven Local Descent cross merge side --include='*.lean' | cut -d' ' -f2 | sort -u)
bash replay.sh
```

[replay.sh](replay.sh) rebuilds the extensions, performs individual kernel replays, runs fresh replays of Eleven, Combined, Merged and Successors and compares the audit and diagnostic outputs. The [latest audit](side/proof-audit.txt) covers 448 theorem declarations, including helpers, in 22 new modules. The eleven audits together cover 21,458 declarations across 257 modules including generated proofs. Only propext, Classical.choice and Quot.sound are permitted as axiom dependencies. See the [build log](side/build.log), [previous audit](merge/proof-audit.txt), [OpenAI source checksums](upstream.sha256) and [license](LICENSE.openai).

The new group and catalog proofs use ordinary kernel reduction. SixSide is independent of the order-nine and order-ten solver traces. Successors imports Merged to retain the previous unrestricted finite bound. The JSON file, optimizer and Python checks are not inputs to Lean.

For quick checks run

```sh
python3 -S side/verify.py | diff -u side/verify.log -
python3 -S side/recreate.py | diff -u side/recreate.log -
```

The first command verifies integer combinations and coverage independently. The second compares regenerated Lean files byte for byte. To rediscover the coefficients, use a scratch copy of side with NumPy 2.3.5, SciPy 1.17.0 and SymPy 1.14.0. Run `python3 find.py` there, then `python3 -S verify.py` and `python3 -S recreate.py`. Other versions may choose different multipliers. To regenerate the much earlier traces separately use CaDiCaL 2.1.2 on PATH as cadical with `python3 nine/regenerate.py` and `python3 ten/regenerate.py`.
