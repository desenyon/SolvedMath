# Dilation Errors in Complementary Sequences

**Naitik Gupta** · Mathematics preprint · 2026

[Read the PDF](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Python verifier](verify.py) · [Lean](../../SolvedMath/Dilation.lean)

Suppose $a_n=b_{hn}+b_{kn}$ with $1\le h<k$. For every positive multiplier $t$ up to $h+k$, the values of $tb_n-b_{tn}$ fill an interval. At $t=h+k+1$ this still holds exactly when $h=1$ or when $h=2$ and $k$ is odd. No larger multiplier gives an interval. The paper also proves that every attained value has positive limiting frequency.

The block construction builds on [paper 00](../00-gaps/).

**Source problem**  [Kimberling · OEIS A304799, comment (4)](https://oeis.org/A304799)

## Computational checks

90 parameter pairs and 2,820 multiplier tests against direct construction. [Recorded output](verification.txt)

From the [repository root](../../), run `python3 scripts/reproduce.py all --only 7`. The rebuilt PDF and output go to `build/07-dilation/`.

## Formal verification

Paper 07, Theorem 1 and Section 3. The Lean file is `SolvedMath/Dilation.lean` inside the Lean project. The namespace is `SolvedMath.Dilation`. It imports only `Std` and was checked with Lean 4.19.0.

### What Lean proves

The input is the block model in Lemma 3. The definition `B` gives its second row exactly. The proposition `Bits q h z` restates the four bit laws using quotient and remainder identities, with k = q − h. In particular, hm + 1 = q(i + 1) gives floor(km/q) = m − i − 1. The theorem `initial` derives the two initial bits. The definition `attained` uses the equation tB(n) = B(tn) + v to avoid truncated subtraction.

- `block` and `balance` give the block and carry identities.
- `range_one`, `small_bounds` and `small_range` prove the exact range for every 1 ≤ t ≤ q. This includes t = k in OEIS A304799, comment (4).
- `large_missing` and `large_gap` prove that when t ≥ q + 2, the missing value t − 2 lies strictly between attained values.
- `border_support` gives the complete support at t = q + 1 in terms of bit pairs. `border_obstruction` excludes a pair of zero bits in the forbidden cases. `pairs_one` and `pairs_two` construct all four pairs in the allowed cases, including q = 3 and 5. `border_range` proves the exact interval there.
- `interval_criterion` combines all cases. Under the stated block laws, with q ≥ 3, 1 ≤ h and 2h < q, the positive multipliers giving intervals are exactly those in Theorem 1.

### What remains outside Lean

Lean does not construct a complementary pair, derive the block laws from the original equation, prove uniqueness, or prove the frequency theorem or its corollary. Those details are needed to apply the formal result to the original question.

[Verification guide](../../VERIFICATION.md) · [All papers](../../README.md)
