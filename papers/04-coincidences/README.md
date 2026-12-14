# Coincidences Between Consecutive Shifts of a Complementary Equation

**Naitik Gupta** · Mathematics preprint · 2026

[Read the PDF](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Python verifier](verify.py) · [Lean](../../SolvedMath/Coincidences.lean)

Changing the constant in $a_n=b_{2n}+b_{4n}+c$ also changes the complementary row $B$. Only the step from $c=2$ to $c=3$ changes the entire first row by a constant. The rows for 6 and 7 coincide infinitely often. The number of coincidences below $N$ is $O(N^{\log_3 2})$, so consecutive coincidences can be arbitrarily far apart.

**Source problem**  [Kimberling and Moses · Examples 11 and 12](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=10)

## Computational checks

264 offsets and 100,000 terms per comparison. The first discrepancy for offset 20,000 occurs at index 5,004. [Recorded output](verification.txt)

From the [repository root](../../), run `python3 scripts/reproduce.py all --only 4`. The rebuilt PDF and output go to `build/04-coincidences/`.

## Formal verification

Paper 04, Section 4, Theorem 4 and equation (7). The Lean file is `SolvedMath/Coincidences.lean` inside the Lean project. All declarations below are in `SolvedMath.Coincidences`. It imports only `Std` and was checked with Lean 4.19.0.

### What Lean proves

- `hit` follows the two branches of the stopping rule and tests whether the terminal multiple of three is zero. The predicate `marked` represents the positive indices 3m at which the rule predicts equality. `infinitely_many` produces a marked index beyond any prescribed bound.
- `progression_bound` counts hits along every progression of nonnegative integers with positive step coprime to three. Among the first $3^d$ entries it gives at most $2^{d+1}-1$ hits, including zero if present. Splitting into three branches gives at most one hit on one branch and two shorter progressions on the others. This is an alternative to the paper's depth-counting argument.
- `same_bits` and `row_equal` prove the equivalence between the stopping rule and equality of the two explicit rows displayed in the proof. The parameter `true` selects offset 6 and `false` selects offset 7. The definition `row` restores 7i + 1 to the table of errors.
- `row_sparse` proves that for N ≤ $3^d$ there are at most $2^{d+1}-1$ equalities below 3N. Between successive powers of three this implies the paper's power bound. The conversion to real logarithms is informal.
- `empty_interval`, `unbounded_gaps` and `row_gaps` prove that for every g there are equalities more than g apart with no equality strictly between them.

### What remains outside Lean

The formal argument starts from the displayed explicit rows. It does not derive them from the original complementary equations, determine the sign at unequal terms, prove the limiting densities or cover the other offsets. In particular the Lean result alone does not settle the original problem.

[Verification guide](../../VERIFICATION.md) · [All papers](../../README.md)
