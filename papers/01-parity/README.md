# The First Parity Imbalance in Words Avoiding a Single Pattern

**Naitik Gupta** · Mathematics preprint · 2026

[Read the PDF](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Python verifier](verify.py) · [Lean](../../SolvedMath/Parity.lean)

For a forbidden binary word of length $m$, compare the numbers of avoiding words with even and odd weight. Let $p$ be the least positive period of the forbidden word and $q$ its least period not divisible by $p$, counting $m$ as a period. If $q$ exists, the first absolute difference above one occurs at length $m+p+q$ and equals two. Otherwise the difference stays at most one in absolute value. The sharp universal test length is $3m-1$.

**Source problem**  [Ilić, Klavžar and Rho · Conjecture 5](https://doi.org/10.37236/2178)

## Computational checks

4,502 patterns across alphabets of size 2, 3 and 4. Short cases also use direct enumeration. [Recorded output](verification.txt)

From the [repository root](../../), run `python3 scripts/reproduce.py all --only 1`. The rebuilt PDF and output go to `build/01-parity/`.

## Formal verification

The Lean file `SolvedMath/Parity.lean` proves **Theorem 1 and Corollary 2** of `main.tex` for every nonempty binary pattern. It imports only `Std`. All names below belong to `SolvedMath.Parity`.

### What Lean proves

- `binary_criterion` shows that the absolute parity index is always at most one precisely for powers of unbordered words. It also proves that testing through length 3m−1 suffices.
- `binary_first` proves that when p is the least positive period and q is the least period not divisible by p, the first exceptional length is m+p+q and the absolute imbalance there equals two. The lemmas `least_exists` and `off_exists` supply these periods for every nonempty pattern outside the balanced class.
- `binary_sharp` proves that a zero, m−2 ones and a final zero attain the test bound for every m ≥ 3.

The file indexes bits from zero. A pattern consists of the first m bits of a Boolean sequence. The signed sum `mass` chooses each successive bit by adding the zero branch and subtracting the one branch. Thus a word with w ones contributes (−1)^w. The function `parity` applies this sum to the indicator that the pattern never occurs. The predicate `Pure` describes a period dividing m whose initial block has no shorter positive period.

### Proof map and limits

Section 2's period arguments are `pure_iff` and `period_gap`. The latter uses subtraction of periods. Section 3's binary counting identities are proved in `word_partitions`, using `peel_tail`, `overlap` and `partition_pointwise`. The theorem `partitions_identity` converts them to convolution equations. Section 4's two cases are `first_inverse` and `bounded_inverse`. The intermediate counting identities are proved inside Lean and are absent from the hypotheses of the three final results.

Section 5 remains informal. The exponential lower bound in Theorem 5 and the digit-sum extension in Theorem 6 use the arguments in the manuscript.

[Verification guide](../../VERIFICATION.md) · [All papers](../../README.md)
