# Frankl’s conjecture through weighted projections

Private Lean 4.34.1 checkpoint, 17 December 2026. **Frankl’s union-closed sets conjecture remains open in this work.** This directory contains equivalences, necessary conditions, and tests of possible approaches. It makes no priority claim.

## Exact claim and source

[Frankl/Base.lean](Frankl/Base.lean) uses the definition from the earlier checkpoint. For every finite union-closed family of finite sets with at least one nonempty member, some element belongs to at least half the sets. Compare [Tian, introduction, page 1](https://arxiv.org/pdf/2608.25147#page=1) and [Costa and Sadhu, abstract](https://arxiv.org/pdf/2610.02295#page=1). We allow the empty set as a member, do not require it, and do not require the ambient type to be finite. The active ground set is the union of all rows. Each row occurs exactly once.

[Utku Erol's record, DOI 10.5281/zenodo.25307943](https://doi.org/10.5281/zenodo.25307943) reports equivalence for monotone weights, credits Peng for a coupling equivalence, and describes the dyadic expansion and tensor idea. The abstract says its general-weight equidistribution step is unformalized. The record was available through DataCite. The full files were inaccessible during this check. The proof here uses a finite second-moment calculation. Its scope ends at the statements below. It does not formalize entropy or Sawin's coupling question. Inspiration for comparing fractional and integral certificates also came from [OpenAI family 175](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/175.md). No proof from those external papers is imported.

## What Lean proves

Write r(i) for row i and d_y(i) for +1 when y belongs to that row and −1 otherwise. A weight w is increasing if r(i) ⊆ r(j) implies w(i) ≤ w(j). Define the score of y as the sum over i of w(i)d_y(i).

| Theorem in namespace Frankl | Statement equivalent to the conjecture |
| --- | --- |
| [weighted_iff](Monotone.lean) | For every positive integer increasing weight, some coordinate has nonnegative score. |
| [real_iff](Mass.lean) | For every nonnegative real increasing weight, some active coordinate has nonnegative score. |
| [universal_iff](Universal.lean) | For each family there is one probability law on active coordinates with nonnegative expected score for **every** nonnegative increasing weight. |
| [simultaneous_iff](Universal.lean) | One law reaches half in expectation on **every upper ideal** of rows. An upper ideal contains all rows extending any of its rows. The empty ideal imposes only 0 ≥ 0. |
| [restricted_iff](Restriction.lean) | It suffices to prove weighted abundance under the projection and deletion restrictions in Constrained. |

In the law statements only the values on the active ground set count. The nonnegative function used to encode a law can be arbitrary off that set. The same law works across all tests on the **same** family. These equivalences do not establish the existence of such a law for arbitrary families unconditionally.

## The finite rounding proof

[Dyadic](Dyadic.lean) realizes a row of weight 2^k by appending every subset of k auxiliary bits. Use nested initial intervals and normalize by the least power of two. The expanded family is union-closed. For each auxiliary bit, deleting it pairs its appearances with distinct omissions. At least one row has no available bits, so the inequality is strict. An abundant element must come from the original ground.

[Round](Round.lean) rounds down to powers of two. [Tensor](Tensor.lean) uses n disjoint copies of the family and assigns tuple u the product v of its row weights. Its rounded weight a satisfies v/2 < a ≤ v. Permuting the copies preserves a, so a coordinate that succeeds in one copy succeeds in all.

For a fixed coordinate write M for total weight, D for its signed score and L for the sum of M d_y(u_i) − D over the n copies. [Variance](Variance.lean) and [Bound](Bound.lean) prove

    ∑ v L = 0,        ∑ v L² = n (M² − D²) ∑ v.

The sums are over all tuples. Distinct centered columns have zero mixed moment. The rounding estimate uses the exact identity

    v(L² + 16nL − 8n²) − 24na(L − n)
      = 2(v − a)(L + 2n)² + (2a − v)(L − 4n)² ≥ 0.

If D is negative, then D ≤ −1 and M times the sum of the signs on the tuple is at most L − n. An abundant rounded coordinate therefore forces 8n ≤ M² − D². The integer theorem takes n = floor(M²/8) + 1, a contradiction. The argument never enumerates this large product. For real weights, a hypothetical strictly negative maximum score survives rounding w to floor(Nw) + 1 for sufficiently large integer N.

[Separate](Separate.lean) and [Mix](Mix.lean) give the common law by finite induction. Remove one coordinate and consider the cone of tests on which it loses strictly. A successful mixture on the remaining coordinates can be extended by adding the removed coordinate with a suitable nonnegative coefficient. The coefficient is the infimum of the admissible upper bounds on that losing cone. The zero case is proved separately. Normalize the coefficients and test indicator weights of upper ideals.

## The remaining obstruction

[Minimum](Minimum.lean) chooses a hypothetical weighted failure with as few active coordinates as possible for its ambient type. It has no singleton row. For any nonempty proper subset K of the ground, project every row onto K and merge duplicates. Let m(A) be the sum of the weights of rows whose trace is A.

The smaller projected family admits common laws by minimality. For **every** such law p there must be traces A ⊊ B with

    p(A) < 1/2 < p(B),          m(A) > m(B).

[Crossing](Crossing.lean) proves the threshold condition. If the displayed decrease never crosses the threshold, set z(B) to the maximum of zero and the masses m(A) of negative-score traces contained in B. Then z is increasing, dominates m on negative traces and is bounded above by m on positive traces. It would have negative expected score, contradicting the common law. [Projection](Projection.lean) checks the mass identities and preservation of every retained coordinate's score.

When deleting just x, [Delete](Delete.lean) and [Least.one_drop](Restriction.lean) prove that A is nonempty, that A, A ∪ {x} and B ∪ {x} are rows, and that B is absent. The first two rows have positive weights. Moreover

    w(B ∪ {x}) < w(A) + w(A ∪ {x}).

The pair A,B can depend on p. This concerns a least weighted failure. The reduction may change the family, so the conditions need not hold for a given ordinary counterexample without that reduction. The remaining task is to rule out failure under all of these conditions.

## Independent tests and limitations

[tests.py](tests.py) checks the rounding identity, product moments and symmetry, and small examples of the crossing step. [grid.py](grid.py) reconstructs the previous 19-coordinate example. In the projection P and the paired family T the sets of frequent coordinates are disjoint. Equal probability on any one of the six R and any one of the twelve U coordinates succeeds simultaneously on every upper ideal of P, T and the original family. The script checks this by injecting the rows missing both into distinct supersets containing both. All other rows have zero or positive average sign. These calculations are independent of Lean. [The separate support-size argument](limits.md) explains why fixed-size mixtures cannot suffice universally. Only its numerical constants have been tested here.


For reproduction see the [combined instructions](README.md).
