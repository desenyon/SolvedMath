# Gap Frequencies in a Complementary Sequence of Kimberling and Moses

**Naitik Gupta** · Mathematics preprint · 2026

[Read the PDF](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Python programs](anc/) · [Lean](../../SolvedMath/Gaps.lean)

Mark block $i$ when $b_{3i+1}=4i+2$. The first eleven marks are 1, 5, 7, 10, 13, 14, 17, 19, 23, 25 and 28. A gap of five first appears between 68 and 73. No longer gap occurs. The marked blocks have density $2/5$, and the paper determines the limiting proportion of gaps of each length.

This is the [original preprint](https://github.com/desenyon/gap-frequencies) with a new Lean development. The sequence verifier reports one-based positions, so subtract one from both endpoints to match the paper. See [the reproduction notes](anc/README.txt).

**Source problem**  [Kimberling and Moses · Conjectures 18 and 19](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=15)

## Computational checks

1,000,000 blocks. Two exact methods agree on the rounding of all five frequencies. [Recorded output](verification.txt)

From the [repository root](../../), run `python3 scripts/reproduce.py all --only 0`. The rebuilt PDF and output go to `build/00-gaps/`.

## Formal verification

The Lean file proves Proposition 2 and Theorem 1 directly from the two increasing sequences specified in the paper. All declarations are in `SolvedMath.Gaps`.

### What Lean proves

- `Solution` records strict increase, disjointness, coverage of the positive integers, the condition $b_0=1$ and the equation $a_i=b_i+b_{2i}$. The sequence `mark` is defined by a terminating recursion. The theorems `constructed` and `unique` prove existence and uniqueness. To prove uniqueness, `prefix_eq` recovers the first $2n+1$ terms of the second row from the first $n$ terms of the first row.
- `identify` shows that the condition $b_{3i+1}=4i+2$ selects precisely the marks of the recursion. The two arithmetic progressions in `marks` bound the distance to the next mark. The five witnesses in `gap_iff` start at 13, 5, 7, 1 and 68 for gaps of length 1 through 5 respectively, using zero-based indices.
- `power_bound` controls the centered count on any progression of length $3^t$ and step prime to three. Its absolute value is at most $3\cdot 2^t$. The proof of `density` divides an arbitrary initial segment into such blocks and a shorter remainder.
- `gap_and_density` combines both conclusions for any solution. If $C(n)$ counts the marks at indices below $n$, the limit is expressed as follows. For every natural number $m$ there is a threshold beyond which $m|5C(n)-2n|\le n$. For positive $m,n$ this bounds the distance from $C(n)/n$ to $2/5$ by $1/(5m)$.

### What remains outside Lean

Sections 4 through 8 give the individual gap frequencies, the result on finite automata and the parameter extensions. Their proofs are in the paper. The two independent calculations of the five rounded frequencies use the series through depth 36 and direct pattern counts through depth 42.

[Verification guide](../../VERIFICATION.md) · [All papers](../../README.md)
