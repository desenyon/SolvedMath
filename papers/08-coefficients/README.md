# A Dominant Root Does Not Ensure Rationality in Stanley's Coefficient Problem

**Naitik Gupta** · Mathematics preprint · 2026

[Read the PDF](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Python verifier](verify.py) · [Lean](../../SolvedMath/Coefficients.lean)

Singh had already disproved Stanley’s original rationality conjecture. This paper tests a proposed repair. Even a unique simple dominant characteristic root need not make the generating function for coefficient multiplicities rational. The paper also classifies periodic interleavings of two geometric progressions. A general classification remains open.

**Source problem**  [Stanley · MathOverflow 431075 and Singh’s follow-up](https://mathoverflow.net/questions/431075/a-conjectured-rational-generating-function)

## Computational checks

547 polynomial comparisons and 10,604 counts under the separation conditions. [Recorded output](verification.txt)

From the [repository root](../../), run `python3 scripts/reproduce.py all --only 8`. The rebuilt PDF and output go to `build/08-coefficients/`.

## Formal verification

Module `SolvedMath.Coefficients` imports only `Std`. The Lean results cover finite parts of Theorems 1 and 5. Neither theorem about generating functions has been proved in full in Lean.

### What Lean verifies

- **Section 2.1, Lemma 2.** `stopping_scale` finds a power in the interval from 2L inclusive to 2qL exclusive. `local_quarter` proves the strict prefix error bound given the global estimate $8qE_j\le q^j$ and stabilization of the initial coefficients. The paper derives these hypotheses from the construction. The reflected suffix argument remains on paper.
- **Section 3, Lemma 4 and Theorem 1.** `cover_on_run`, `many_runs` and `initial_majority` prove a strict majority of k’s for the actual interval coverage array of the initial product. The proof permits a truncated last row when k = 1. `disjoint_weights`, `merge_cell` and `overlap_cost` bound the total change over a whole overlap, including arbitrary nonnegative bad pairs. `prescribed_overlap` combines the initial size and rounding inequalities with the two strict quarter bounds to prove loss of k’s.
- **Section 4.1, Theorem 5.** `readDigits_radix` proves the place-value rule for the recursive digit-reading function. `gap_formula` is equation (7) with denominators cleared. The `Radix` lemmas prove digit splitting, reflection, adjacent gap bounds and separation. `span_of_small_blocks`, `window_iff`, `symmetric_windows` and `count_separated_blocks` establish the interval and endpoint count.
- **Equation (5).** `finite_count` proves the exact number of integer right endpoints t for which precisely k of the first $q^V$ digit points lie in [t−L+1,t]. The output is twice the kth gap times $q^{V-h}$, with natural subtraction truncating at zero. The inputs require 0 < k < $q^{t_0}$, t₀ ≤ min(h,V), $g_{h-1}+2D_{t_0}\le L$ and $L\le g_h$. There is no input hypothesis about the number or locations of successful windows.

### What remains outside Lean

The manuscript identifies the counts with the coefficients of the polynomial product and constructs the full exponent sequence. It supplies the recurrence argument for signs, the eventual separation from the unit equation and the analytic arguments on rationality and continuation. The formal results do not discharge these steps.

[Verification guide](../../VERIFICATION.md) · [All papers](../../README.md)
