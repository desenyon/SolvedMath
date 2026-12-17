# Finite tests for a simultaneous frequency bound

Private Lean research checkpoint, 17 December 2026. **Frankl’s union-closed sets conjecture remains open in this work.** The new results include a quantitative reduction, an exact finite test for the bound, and an eight-row obstruction to a proposed improvement. No paper or claim of priority is made.

## Scope and source

[Frankl.Conjecture](Frankl/Base.lean) asks whether every finite union-closed family of finite sets containing a nonempty member has an element in at least half the sets. The empty set may be a member. Compare [Tian, page 1](https://arxiv.org/pdf/2608.25147#page=1) and [Costa and Sadhu, abstract](https://arxiv.org/pdf/2610.02295#page=1). Each distinct set is called a row. Its weight w(A) is a nonnegative real, weakly increasing under inclusion. Write V for the union of all rows, n for its size, W for the sum of the weights, and f(x) for the sum over rows containing x.

A weighted failure has 2 f(x) < W for every active element. The [weighted equivalence](weighted.md) explains why it suffices to rule these out. Prior work on weighted equivalence is credited there. This package includes the earlier [projection bound](density.md) and [three-sevenths argument](sevenths.md). The use of a choice of endpoint to cover a decrease came from studying [OpenAI math, family 175](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/175.md).

## Main result

Assume **no weighted failure on fewer than n active elements in the same ambient type**. [Table.through_first](Descent.lean) gives a single probability distribution p on V with

    p(x) ≥ 1/(7n)  for every x in V,
    7 n ∑ p(x) f(x) ≥ 3 n W + ∑ D(x).

Here D(x) sums the weight differences w(A ∪ {x}) − w(A) over rows A missing x for which A ∪ {x} also occurs. Every difference is nonnegative. The same distribution works for every increasing nonnegative weight function on the table. The formula in Lean goes through [pairGap and variation](PairGap.lean), using zero for an absent upper copy and min of the two weights when both copies occur.

In particular the assumption holds for a weighted failure on the fewest active elements, if one exists. The bound cannot be used here as an unconditional three-sevenths guarantee for arbitrary families. The conclusion sought in Frankl’s conjecture is one half.

## A finite criterion

An upper subfamily S contains every row extending one of its rows. Let c(x,S) count its rows containing x. Let b(x,S) count pairs A, A ∪ {x} of rows entering S, with x absent from A, A outside S and A ∪ {x} inside S. Then the real-weight inequality for a proposed p is **equivalent** to the following finite set of linear inequalities, one for each upper subfamily S.

    7 n ∑ p(x) c(x,S) ≥ 3 n |S| + ∑ b(x,S).

[Crossings](Crossings.lean) proves the counting formula for indicator weights. [Layers](Layers.lean) peels off the smallest positive weight times the indicator of the positive rows. The remaining weight is increasing with strictly smaller support. [Linear](Linear.lean) proves additivity of the margin on that cone. These yield [Table.everywhere_iff](FiniteTests.lean) with the probability and lower-bound conditions on p. [Table.finite_descent](FiniteTests.lean) shows that infeasibility forces a weighted failure on fewer than n elements. A table may have exponentially many upper subfamilies.

## How the distribution is obtained

The difficult case is a table admitting a weighted failure of minimum active size. Fix x. Let P be the distinct traces left by deletion of x. Let B consist of the original rows avoiding x. These are smaller active tables in this case. A common law on such a table achieves at least half in expectation for every increasing weight function there. Minimality and the [separation argument](Mix.lean) give a common law q on B and another law p on P.

At trace A write l and u for the weights of the copies without and with x, respectively, with absent copies assigned zero. Test B with l + u + min(l,u). For a retained y, the price at a trace in B missing y is min(l,u). At a trace outside B containing y the price is u. All other prices vanish. These prices cover every decrease of l + u along inclusion. Twice the total price plus the signed test score of y plus D(x) equals 2 f(y) − W + f(x). See [paired_sum](PairGap.lean).

Using q and p in the test and repair respectively gives [Rows.two_laws](TwoLaws.lean).

    3 W + D(x) ≤ f(x) + 2 E_q f + 4 E_p f.

The laws on the right are fixed as w varies. [Blend](Blend.lean) converts the right side into seven times an expectation with probability 1/7 at x. [Everywhere](Everywhere.lean) averages these laws over x. For a table already admitting a common half-frequency law, [Common.anchor](Descent.lean) instead puts one seventh at x and the other six sevenths on that common law, using D(x) ≤ f(x).

## What equality forces

If a least weighted failure has maximum frequency 3W/7, every active element has that frequency. The earlier [pattern of three elements](Sevenths.lean) applies. Lean now also gives the following restrictions.

* [Flat](Flat.lean) proves equal weights for every pair of rows differing in one element. In particular each row missing exactly one active element has the weight of the full row.
* [Pad](Pad.lean) and [Bottom](Bottom.lean) keep all positive nonempty rows and give the empty row their minimum weight. Every f(x) stays fixed. Increasing W this way would violate the bound at equality. Thus the empty row is present and positive, and all rows have positive weight.
* [Avoid](Avoid.lean) proves that for each x some nonempty row A missing x has minimum weight and has no copy A ∪ {x} in the family. More generally, if f is bounded by a, then a − f(x) + D(x) + d − w(∅) ≤ 7a − 3W, where d is the smallest positive nonempty test weight on B. A missing empty row has weight zero.
* [Balance](Balance.lean) proves that every distribution from the simultaneous guarantee has expectation exactly 3/7 for uniform counting on the original family. Uniform individual frequencies need not be inferred from this averaging statement. For a lower subfamily L complementary to an upper S, the bound is

      7 n ∑ p(x) c(x,L) + ∑ b(x,S) ≤ 3 n |L|.

[screened_iff](Normalized.lean) gives an exact reduction of Frankl’s conjecture to a restricted class of strictly positive weighted tables containing the empty row tied with a nonempty row. The half-frequency conclusion for this class remains unproved.

## A limit of simply changing coefficients

[EightRows](EightRows.lean) checks this family of subsets of {0,1,2,3,4}.

    {2,3}  {1,2,3}  {2,4}  {0,2,4}
    {2,3,4}  {0,2,3,4}  {1,2,3,4}  {0,1,2,3,4}

Take x = 3. In B, adjoining 0 always gives a row. In P, adjoining 1 always gives a trace. The two point masses at 0 and 1 are therefore common laws by [Table.adjoin](Deterministic.lean). Under unit weights, x occurs six times and each chosen element occurs three times. For any real a, an attempted strengthening

    k W ≤ f(x) + a E_q f + (2k − a) E_p f

would give 8k ≤ 6 + 6k, hence k ≤ 3. The proposed fraction k/(2k+1) cannot exceed 3/7 with this prescription for arbitrary valid input laws. Changing how the laws are selected is still possible. Element 2 belongs to every row of this example, so the family satisfies Frankl’s conjecture.

See the [current checkpoint](README.md) for reproduction instructions, the new tests and the kernel audit.
