# Why a fixed number of coordinates is insufficient

Private counting argument, separate from the Lean proof. The arithmetic in [tests.py](tests.py) checks the three numerical estimates. The construction and its interpretation below have not been verified in Lean. This concerns a proposed restriction on common laws. It supplies no counterexample to Frankl's conjecture.

For each integer t ≥ 1 there is a separating union-closed family on 2048t active coordinates with the empty and full sets present, no singleton, and the following two properties.

1. The uniform law on all coordinates works on every upper ideal of rows.
2. No law supported on at most t coordinates works on every upper ideal.

Thus the support needed in the simultaneous version can grow at least linearly in the ground size along this sequence, even on families where ordinary abundance is easy.

## Packing

Use 32t positions with 64 symbols each. A coordinate is a position-symbol pair. For every t-element set S of coordinates choose a word of length 32t on this alphabet. Distinct chosen words should agree on fewer than 8t positions. We can choose greedily.

The number of sets S is at most

    4096^t (1 + 1/4096)^(2048t) < 2^(13t).

The first inequality follows by retaining term t of the binomial expansion. The second follows from (4097/4096)^2048 < 2. For any previous word, at most 2^(32t) 64^(24t) words agree at 8t or more positions. Indeed we can specify 8t such positions and fill the remaining 24t arbitrarily. The number ruled out is smaller than 64^(32t) since

    2^13 × 2^32 × 64^24 < 64^32.

Let B_S be S together with the position-symbol pairs of its chosen word. It has size between 32t and 33t. Distinct blocks intersect in fewer than 10t elements. Common word entries contribute fewer than 8t, and the two specified sets add at most 2t.

## A family and its upper ideals

On the ground set V take the intersection-closed family G consisting of V, all sets of size at most 10t, and every interval [S,B_S] for |S| = t. Two members of the same interval intersect in that interval. Members of different intervals intersect in the small layer. Intersecting with V changes nothing. Let F be the family of complements of G.

Every nonempty row in F has size at least 2048t − 33t. The complements of singleton sets separate all coordinates. The full and empty sets are present and no singleton occurs. The uniform law works on any upper ideal omitting the empty row because every row there contains more than half of all coordinates. An upper ideal containing the empty row contains the whole family, where the full row compensates for the empty one.

Now fix any law supported on at most t coordinates, and extend its support to a set S of size t. Consider the upper ideal of rows containing V ∖ B_S. In G these are exactly the members contained in B_S. At least 2^(31t) such members belong to the interval [S,B_S]. They all contain S, so the corresponding rows of F miss the entire support. Every other member contained in B_S has size at most 10t, including those coming from other intervals by the intersection bound. Their number is at most

    ∑_{j=0}^{10t} binom(33t,j) ≤ 2^(10t) (3/2)^(33t) < 2^(30t).

The first estimate uses 2^(10t−j) ≥ 1 in each summand. The second follows from 2^10 × 3^33 < 2^30 × 2^33. On this upper ideal the expected frequency of the law is strictly below half. The ideal is allowed to depend on the proposed support. This does not preclude success with one coordinate on a specified single test.
