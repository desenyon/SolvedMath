# Choosing probability distributions in Frankl’s conjecture

Private Lean research checkpoint, 17 December 2026. **The unrestricted conjecture remains open here.** This checkpoint proves a sharp threshold for a proposed construction on one infinite family of examples. It also gives tests for the construction on general families. It makes no claim of publication or priority.

## Question

[Frankl.Conjecture](Frankl/Base.lean) asks whether every finite union-closed family F containing a nonempty set has an element belonging to at least half its members. Compare [Tian, page 1](https://arxiv.org/pdf/2608.25147#page=1) and [Costa and Sadhu, abstract](https://arxiv.org/pdf/2610.02295#page=1). F may contain the empty set. Each distinct set is one row. The active elements form the union of the rows.

Assign each row A a nonnegative real weight w(A) increasing weakly under inclusion. Let W be the total and f(y) the total on rows containing y. The score is 2f(y) − W. A common law on a family is a probability distribution on its active elements whose mean score is nonnegative for every such weighting. The [weighted equivalences](weighted.md) include the connection between Frankl’s conjecture and existence of a common law on every family. See also the [earlier finite tests](laws.md).

Fix an element x. Let B consist of the rows avoiding x and P consist of the distinct rows obtained by deleting x. Can we choose a common law on B and a common law on P so that their mixture, with share t on B, has nonnegative mean score on F for every w? Neither law is allowed to put probability on x. Success at just one x would suffice for that F.

## Sharp threshold on an infinite family

Use b ≥ 2 disjoint blocks, each with one red and d ≥ 1 ordinary elements. Write s = 2^d and R for all the red elements. In the code b = n + 2. Construct P as the union of two collections.

* In the first collection, a row containing the red element of any block contains the entire block.
* In the second, a row contains all the red elements. Ordinary elements are unrestricted.

Set B = {∅, R}. Take a fresh x and form F by adjoining x to every nonempty row of P, then including both rows of B without x. This family is union-closed, has no singleton, and x occurs in all but two rows. It satisfies Frankl’s conjecture. Only the restriction to a prescribed pivot and mixture is being tested. See [the blocks](TwoBoxes.lean), [the pivot](Attach.lean) and [the exact counts](Columns.lean).

[Palette.sharp](Sharp.lean) gives an equivalence for d fixed and 0 ≤ t ≤ 1.

    For every b ≥ 2 the mixture can be chosen to work on F    ↔    t ≤ 1/s.

The laws may depend on the family. A single choice must handle all increasing weights on each family. The threshold can differ for one fixed b. [Palette.above](Sharp.lean) proves that for t > 1/s, every sufficiently large b gives a counterexample even with unit weights and arbitrary probability distributions on the two active sets. [Palette.no_fixed_share](FixedShare.lean) rules out any universal positive share for a prescribed pivot. These conclusions leave open selecting another pivot or a family-dependent share in general.

For the upper bound on t, F has (s+1)^b + s^b rows. With unit weights the two kinds of retained elements have scores

    red         (1 − s)(s+1)^(b−1) + s^b
    ordinary    (s+1)^(b−1) − 2.

The first law is supported on red elements. When t > 1/s, the best possible mixture has negative score for large b since s^b/(s+1)^(b−1) tends to zero. The Lean proof uses a finite inequality from Bernoulli’s inequality. At d = 2 and b = 5 the scores are −851 and 623 over 4,149 rows. The best equal mixture has score −114.

For the converse, let r be the first red element and z any ordinary element in its block. [Palette.payout](Payout.lean) and [Palette.gain](Adapt.lean) prove

    score_P(g,r) + (s−1) score_P(g,z) ≥ s g(R),
    score_F(w,r) + (s−1) score_F(w,z) ≥ 2 w(R).

Here g and w are arbitrary increasing nonnegative weights on their respective families. To see why the first inequality holds, charge each row missing r to the row obtained by adding r if that gives all reds. Otherwise fill the first block. Charge a row missing z by adding z. Each charge moves upward and can only increase the weight. A target outside the all-red collection gets at most s red charges. A target there containing r must contain z and cannot receive a charge for z. Its unused z contribution, multiplied by s−1, covers all excess red charges. An all-red target gets at most one charge of each kind. The s rows containing exactly R and an arbitrary selection of ordinary elements of the first block receive no red charge. That gives the surplus s g(R). See [Payments](Payments.lean), [Fill](Fill.lean) and [Surplus](Surplus.lean).

For the second inequality use the [monotone section](Relabel.lean) taking ∅ to ∅ and each other row A to A ∪ {x}. It misses exactly R in F. Adding R back changes the combined score by (2−s)w(R), and w(R ∪ {x}) ≥ w(R). The resulting law has probabilities 1/s on r and 1−1/s on z. Both point masses are common laws on their respective smaller tables. For 0 ≤ t ≤ 1/s keep the first law at r. On P take probabilities proportional to 1−st and s−1 on r and z. [Palette.mixP_law](RangeLaw.lean) verifies that this is a common law on P. The total probabilities on F are unchanged. In particular t = 0 works throughout this example family.

## Tests on arbitrary families

These are separate from the two-block-type construction. Assume the smaller families have nonempty active sets. Write D(x) for the sum of w(A ∪ {x}) − w(A) over A in B with A ∪ {x} in F. For a real k ≥ 3 consider the following guarantee with common laws p on B and q on P.

    kW + D(x) ≤ f(x) + 2 E_p f + (2k−2) E_q f.

[Joint.Possible](Targets.lean) requires a single pair for all w. [Joint.duality](Dual.lean) separates a cone of tests on pairs of coordinates and takes marginals. Its [specialization](Optimize.lean) shows that choosing the pair anew for each w is equivalent. Failure is equivalent to three increasing nonnegative weights w, u, v on F, B, P with

    f(x) + 2 f(i) − kW − D(x) + score_B(u,i)
    + (2k−2) f(j) + score_P(v,j) < 0

for every active i in B and j in P. Here f, W and D refer to w. If both smaller tables have common laws and k > 3, any such witness forces every common law on P to have negative mean F-score at w.

[Joint.endpoint](Frontier.lean) assumes a common law on B. Feasibility for arbitrarily large k is equivalent to a single common law on P working on F for every w. By [Joint.block_iff](Transfer.lean), failure of that transfer is equivalent to weights w, v with score_F(w,j) + score_P(v,j) < 0 at every retained j. The proof of the endpoint extracts a uniform negative margin from this finite test.

When the guarantee holds, some active element has (2k+1) f(y) ≥ kW + D(x). For a hypothetical weighted failure with the fewest active elements in the same ambient type, k = 3 always works. [Least.four_or_tests](LimitCases.lean) gives either an element reaching 4W/9 or a triple of witness weights at every pivot. The witnesses may differ across pivots. Eliminating the second alternative is open here. [Boundary.threshold](LimitCases.lean) rules out k > 3 at equality in the earlier three-sevenths estimate for such a failure. Neither 4/9 nor 3/7 is asserted here as a universal frequency bound on arbitrary families.

The methods draw on the fractional covering argument in [OpenAI family 175](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/175.md) and comparisons of weighted local scores used in earlier directed-graph work based on [family 173](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/173.md). All proofs here are supplied as Lean sources. No theorem from those projects is assumed.

See the [current checkpoint](README.md) for reproduction instructions.
