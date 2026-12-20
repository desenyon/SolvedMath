# Weight bounds at arbitrary orders for the directed triangle problem

These are necessary conditions on a hypothetical minimum weighted obstruction. They leave the unrestricted Caccetta–Häggkvist triangle conjecture open. All seven modules discussed here are independent of the order-eleven computation.

## Setting

Let $r$ be a relation on a finite vertex set $V$, $O_x$ its successors at $x$, $I_x$ its predecessors, and $w(S)=\sum_{i\in S}w_i$. For integer vectors define
$$
(Mw)_i=3w(O_i)+w_i-w(V).
$$
Reversing the relation gives the transpose matrix. A weighted obstruction is an orientation without directed triangles admitting $w>0$ with $Mw>0$ coordinatewise. The hypothesis `Least r` means it has minimum order among all such obstructions. This suffices without any requirement on the number of arcs.

The hypothesis `Levels r p q a` specifies positive integer vectors and a positive integer $a$ such that
$$
Mp=M^Tq=a\mathbf1,\qquad W=p(V)=q(V).
$$
The earlier reduction supplies these vectors under minimality. All references to $p,q,a$ below use both hypotheses. Without level vectors the response and reflection lemmas have the weaker assumptions specified below.

## Positive responses and one-vertex deletion

In [Positive.lean](Positive.lean), a response at $x$ is an integer vector $z\ge0$ with $Mz=b e_x$ for $b>0$. Here $e_x$ is the unit vector at $x$. The lemma `Response.positive_off` gives $z_i>0$ for every $i\ne x$ from the response hypothesis alone. For a proof, fix a vanished coordinate $y\ne x$ and minimize $b$ among responses with this property. Each row $i\ne x$ has $z_i\equiv z(V)\pmod3$. The zero at $y$ makes $z(V)$ divisible by three. Hence every coordinate off $x$ is divisible by three, and subtracting these coordinates from the total gives the same divisibility at $x$. Dividing the response by three contradicts minimality of $b$.

Signed reflection is the implication $Mw\ge0\Rightarrow w\ge0$ for all integer vectors. The earlier response construction for the transpose, followed by the preceding positivity result, gives `Reflects.positive_off`. If $Mw\ge0$ and $(Mw)_y>0$, then $w_x>0$ for every $x\ne y$. Indeed, pair $Mw$ with a response at $x$ for the transpose. The dot product is positive from the $y$ term and equals a positive multiple of $w_x$.

Since minimality implies reflection, `Least.strict_half` strengthens the universal weight bound to
$$
2p_x>a.
$$
Use $w=2p-ae_x$. Every matrix entry is at most two, so $Mw\ge0$. A successor of $x$ exists and its row has coefficient $-1$ at $x$, giving a strict surplus there.

The deletion result `Least.erase_rigid` concerns an assignment $w$ with $w_x=0$ and $w_i>0$ for all $i\ne x$. If $(Mw)_i\ge0$ for all $i\ne x$, then **every one of those rows is zero**. No sign assumption is imposed on $(Mw)_x$.

Take a response $z$ at $x$. If $z_x=0$, add enough of it to $w$ to make the exceptional row nonnegative. A strict surplus elsewhere would then force a positive coordinate at $x$. If $z_x>0$, take any feasible vector $u>0$ with $Mu>0$ and form $z_xu-u_xz$. Its coordinate at $x$ is zero and it has a strict surplus everywhere else. Adding a sufficiently large multiple of $w$ makes the vector nonnegative while retaining those strict surpluses. This contradicts the earlier proper-subset lemma applied to $V\setminus\{x\}$.

## A test for vertices without a common predecessor

For [DiscountTest.lean](DiscountTest.lean), fix a vertex $x$ and let $D$ be **any** subset of $V\setminus(\{x\}\cup I_x)$ such that no vertex of $D$ has a common predecessor with $x$. Set $m=p_x$ and $t=2m-a>0$. Take arbitrary nonnegative integer weights $w$ supported on $D$ with $s=w(V)>0$. If
$$
tw_j<sp_j\qquad(j\in D),
$$
then `Least.unshared_test` gives some $i\notin I_x\cup\{x\}$ with
$$
t(Mw)_i>s(a+m).
$$

To prove this, put $f=sp-tw-sm e_x$. Its coordinate at $x$ vanishes and every other coordinate is positive. A predecessor of $x$ has no successor in $D$ and lies outside $D$. Thus its row of $Mw$ equals $-s$ and its row of $Mf$ is zero. For each other surviving vertex $i$,
$$
(Mf)_i=s(a+m)-t(Mw)_i.
$$
The proper-subset lemma on $D$ gives a $y\in D$ with $(Mw)_y\le0$, so $(Mf)_y>0$. Deletion rigidity forces a negative row of $Mf$ elsewhere among the surviving vertices, as required.

Two choices of $w$ give concrete restrictions.

* Taking $w=p\mathbf1_D$ gives `Least.unshared_strict`. Either $p_x>a$ or $a+p(D)\le2p_x$. If both alternatives failed then $s=p(D)>t$, and the conclusion would contradict $(Mw)_i\le2s$ and $2t\le a+m$.
* Taking $w=\mathbf1_D$ gives `Least.unshared_hits`. Whenever $2t\le |D|a$, the strict half bound verifies the hypothesis on each $w_j$. Some $i\notin I_x\cup\{x\}$ satisfies
  $$
  6|O_i\cap D|+2\mathbf1_{i\in D}>3|D|+6.
  $$
  In particular, for $4p_x\le5a$, every three vertices satisfying the conditions on $D$ have a common predecessor outside $I_x\cup\{x\}$. This is `Least.unshared_triple`.

## Degree two

[StrictPrice.lean](StrictPrice.lean) proves `Least.indegree_two_strict` and its reverse `Least.outdegree_two_strict`.
$$
|I_x|=2\ \Longrightarrow\ p_x>a,\qquad
|O_x|=2\ \Longrightarrow\ q_x>a.
$$
For $I_x=\{u,v\}$ put $D=V\setminus(\{u,v\}\cup O_u\cup O_v)$. The overlap of $O_u$ and $O_v$ contains $x$. Counting covered mass by the level equations gives
$$
W+3p_x\le2(p_u+p_v)+2a+3p(D).
$$
The earlier neutral-mass estimate gives $9(p_u+p_v)\le4W-5a-7p_x$. Combining yields $W+41p_x\le8a+27p(D)$. If $p_x\le a$, the discount test gives $a+p(D)\le2p_x$, hence $W+19a\le13p_x$, impossible.

## Two targets covering the predecessors

[ResponseCover.lean](ResponseCover.lean) proves `Least.two_cover_price`. Suppose $y,z$ both differ from $x$ and $I_x\subseteq I_y\cup I_z$. The two targets may coincide. At **any indegree** this forces $p_x>a$.

The proof first extends the earlier replacement bound. Under minimality alone, if $|B|\ge2$ and all of $B$ sends to all of $C$, then
$$
w(B)+3w(C)\le w(V)
$$
for every $w\ge0$ with $Mw\ge0$. For a positive vector with positive surpluses, replace $B$ by a single vertex of weight $w(B)$. Let all surviving predecessors of $B$ send to it and let it send to $C$. Triangle-freeness holds and all surviving rows keep at least their former surpluses. Minimality forces a nonpositive surplus at the new vertex. For weak inequalities apply this result to $u+(u(V)+1)w$, where $u$ is any feasible vector. Since all entries are integral, even a violation by one for $w$ would force a violation for the perturbed vector. The two lemmas are `Least.biclique_positive` and `Least.biclique_nonnegative`.

Take a transpose response $w$ at $x$, with $M^Tw=b e_x$ and $s=w(V)$. Apply the extended bound to the reversed graph with $B=\{x,y\}$ and $C=I_x\cap I_y$. Since $w_y>0$, the lemma `Least.response_inter` yields $3w(I_x\cap I_y)+w_x<s$. The same holds for $z$. The covering assumption now gives
$$
3w(I_x)+2w_x<2s,\qquad b=3w(I_x)+w_x-s<s.
$$
Pairing $Mp=a\mathbf1$ with $w$ gives $as=p_x b$, so $p_x>a$.

## Fractional covers and a simultaneous bound

[Fractional.lean](Fractional.lean) generalizes the two-target argument. Fix $x$ and nonnegative integer costs $c$ with $c_x=0$. Let $C=c(V)$. If every $i\in I_x$ satisfies $c(O_i)\ge B$ for some positive integer $B$, then `Least.fractional_cover` gives
$$
Ba < (C-B)p_x .
$$
Consequently $C\le 2B$ forces $p_x>a$ by `Least.fractional_cover_price`. This includes rational fractional covers by clearing denominators. The hypotheses are minimality and the level equations. Neither a bound on the order nor maximality in arcs is needed.

To see the extra scope in the covering condition, consider six rows on four targets, with the six distinct two-element subsets as their supports. Any two targets miss the complementary row. Unit costs cover every row twice at total cost four. This example illustrates the set system only. It gives no example of a minimum obstruction.

Here is the stronger estimate behind the proof. Fix a transpose response $M^Tw=b e_x$, with $s=w(V)$. For every $y\ne x$ put $T_y=I_x\cap I_y$. By the preceding intersection estimate,
$$
3(a+p_x)w(T_y)<(a+p_x)(s-w_x)
=3p_x w(I_x)-a w_x\le 3p_x w(I_x).
$$
The equality uses $as=p_x b$ and $b=3w(I_x)+w_x-s$. The same response works for all targets. In particular, if $p_x\le a$, each target other than $x$ receives edges from strictly less than half of the predecessor mass. This is `Least.predecessor_packing`.

Now take any $C>0$ with $c_x=0$. Multiply the strict inequalities by $c_y$ and add. At least one coefficient is positive. Interchanging the sums yields
$$
(a+p_x)\sum_{i\in I_x} w_i c(O_i)<p_x C w(I_x).
$$
Thus some $i\in I_x$ has $(a+p_x)c(O_i)<p_x C$ by `Least.light_predecessor`. The cover bound follows since every row costs at least $B$, and $I_x$ is nonempty by reverse feasibility. A remaining issue is to construct a sufficiently cheap cover from the graph hypotheses at a vertex with $p_x\le a$.

## Congruences after a deletion

Suppose $r$ is a minimum weighted obstruction. Give $x$ weight zero and every other vertex positive integer weight. If every surviving row has $(Mw)_i\ge0$, deletion rigidity makes all these rows zero. The exceptional row is strictly positive by reflection applied to $-w$. Thus $w$ is a response at $x$.

[WalkTest](WalkTest.lean) first divides out common factors of three to obtain such a response whose total $s$ is prime to three. On the surviving vertices put
$$
f_0(i)=0,\qquad f_{t+1}(i)=1-3\sum_{j\in O_i\setminus\{x\}}f_t(j).
$$
The row equalities give $sf_t(i)\equiv w_i\pmod{3^t}$ by induction for this normalized response. Sum over the surviving vertices and cancel $s$. Hence $\sum_{i\ne x}f_t(i)\equiv1\pmod{3^t}$ at every depth.

[DeleteWalk](DeleteWalk.lean) takes the first two depths. If $n$ is the original order and $e$ counts arcs after deletion, then $n\equiv2\pmod3$ and $9\mid n-2-3e$. In particular at orders twelve and thirteen, every such weighting has a surviving vertex with $3w(O_i)+w_i<w(V)$. This rules out the hypothesized deletion weights only. It does not exclude a minimum obstruction at either order.

The [audit](audit.txt) records all 98 theorem declarations including helpers in these seven modules. Use `bash replay-proof.sh --structural` from the parent directory.
