# Three sevenths in a least weighted failure of Frankl’s conjecture

Private Lean checkpoint, 17 December 2026. **Frankl’s conjecture remains open in this work.** These files give necessary conditions on a hypothetical failure. They include no paper or claim of priority.

## What the bound means

[Frankl.Conjecture](Frankl/Base.lean) asks whether every finite union-closed family of finite sets having a nonempty member has an element in at least half its members. Compare [Tian, page 1](https://arxiv.org/pdf/2608.25147#page=1) and [Costa and Sadhu, abstract](https://arxiv.org/pdf/2610.02295#page=1). Rows are distinct and the empty set is allowed. Only the union V of all rows needs to be finite.

Give each row A a nonnegative real weight w(A), increasing weakly under inclusion. Write W for total weight, f(x) for weight containing x, and f(x,y) for weight containing both. A failure has 2f(x) < W for all x in V. The [weighted equivalence](weighted.md) and [minimum construction](Minimum.lean) show that if the conjecture fails, there is a weighted failure minimizing the number of active elements in its ambient type. The reduction may change the family. For **every such minimum weighted failure**, [Least.three_sevenths](Switch.lean) proves

    max f(x) ≥ 3W/7.

The earlier [row-count estimate](density.md) of (2/5 + 1/(5N)) W for N rows also holds. The new bound is stronger when N > 7. These conclusions do not imply a 3/7 lower bound for arbitrary families. The proof relies on the full half-frequency property for smaller active ground sets.

[Frankl.sevenths_iff](Sevenths.lean) proves that the original conjecture is equivalent to proving the half-frequency conclusion for the restricted class Refined. This is a reduction. The remaining implication from the restrictions to a half-frequency element is unproved.

## Why three sevenths appears

For a family with weights h, the score of y is the weight containing y minus the weight missing y. Fix x in V and delete it from each row. Let P be the set of distinct traces. Let B consist of traces that occur as original rows without x. Write l(A) for w(A), u(A) for w(A ∪ {x}), with absent rows given weight zero. The projected weight m = l + u preserves scores for all retained elements.

1. Both P and B are smaller union-closed families. In a least weighted failure both have a nonempty member. On B, l + 2u is increasing, since an upper copy propagates by union to every larger trace. By minimality there is a y other than x with nonnegative score T(y) for this weight on B. See [Lower](Lower.lean).
2. When A ⊆ D in P and m(A) > m(D), A has both copies, D has only its upper copy, and the decrease is at most l(A) ≤ u(A) ≤ u(D). See [Charges](Charges.lean).
3. For **any** retained y, charge e(A) = u(A) if A belongs to B and misses y, or if A lies outside B and contains y. Otherwise charge zero. A decrease is covered at its smaller endpoint when that endpoint misses y. If it contains y, the larger endpoint contains y too, so its charge covers the decrease. The identity in [Switch](Switch.lean) gives

       2 ∑ e(A) + T(y) = 2 f(y) − W + f(x).

4. The [repair argument](Repair.lean) produces an increasing nonnegative weight on P differing from m by at most e at every trace. Minimality gives some z with nonnegative repaired score, so W ≤ 2f(z) + ∑ e(A). Combine these inequalities using the y from step 1 to get

       3W ≤ f(x) + 2f(y) + 4f(z).

   The coefficients sum to seven. At this stage y and z may coincide.
5. If a charged trace never pays for a decrease whose endpoints agree about membership of y, it can pay half its price. Every decrease crossing from missing y to containing y has both endpoints charged. Let S(y) be the sum of the original prices of traces eligible for this halving. [Least.gain](Saving.lean) proves for each retained y and some retained z

       3W + S(y) + T(y) ≤ f(x) + 2f(y) + 4f(z).

The choice of endpoint adapts the cover comparison in [OpenAI math, family 175](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/175.md) to comparable pairs of traces. No external theorem about these families is assumed.

## Equality imposes a pattern on every element

If the maximum equals 3W/7, every x has that frequency, by the first inequality with x fixed. For **each x** the theorem [Boundary.pattern](Sevenths.lean) gives distinct x, y, z satisfying all of the following.

| Constraint | Conclusion |
| --- | --- |
| Overlaps | f(x,y) ≤ W/7 and f(x,z) ≥ 3W/14 |
| Cover | Every row containing z contains x or y, including rows of zero weight |
| Missing two elements | V ∖ {x,y} is absent and V ∖ {x,z} is present |
| Paired rows | Whenever A belongs to B, misses y and has u(A) > 0, then l(A) = u(A) |
| Rows with only an upper copy | Whenever A lies outside B, contains y and has u(A) > 0, it contains z |

[Equality](Equality.lean) shows that T(y) ≥ 0 forces T(y) = S(y) = 0. A common law is a probability on elements whose expected score is nonnegative for every increasing nonnegative weight on the same family. Using the common law on B with the additional test l gives the low overlap in [Overlap](Overlap.lean). Testing u under a common law on P gives the high overlap in [Direction](Direction.lean).

Every element with positive probability in the latter law must attain zero repaired score. A deficit on any term of the score comparison would contradict this. [Saturation](Saturation.lean) chooses a repair that never raises an original trace. Thus a paired trace missing y with positive u cannot contain z. [Triple](Triple.lean) uses unions with such a trace to handle even zero-weight rows. [Extremes](Extremes.lean) chooses a second repair bounded below by u. This forces the paired weights to agree and gives the other missing-row condition.

## Limit of an approach using counts alone

The following is an arithmetic example. Each column gives membership in y and z in that order.

| Weight class | 00 | 01 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: |
| Only the lower copy exists | 2 | 0 | 0 | 2 |
| Lower copy in a pair | 2 | 0 | 1 | 1 |
| Upper copy in a pair | 2 | 0 | 1 | 1 |
| Only the upper copy exists | 0 | 2 | 0 | 0 |

These numbers have W = 14, each single frequency 6, and overlaps 2 and 3. They meet the score identities and selected inequalities checked at the end of [verify_switch.py](verify_switch.py). The table discards inclusion relations, individual traces, common-law constraints across all tests, and compatibility between pivots. No realization by a union-closed family is asserted. Ruling out equality would still leave the interval between 3/7 and 1/2.

For reproduction and subsequent results see the [current checkpoint](README.md).
