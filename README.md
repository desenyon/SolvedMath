# SolvedMath

**Naitik Gupta** · Ten mathematics preprints · December 13, 2026

The first paper begins with a gap of five between marked blocks 68 and 73. Can the gap ever reach six? The [proof](papers/00-gaps/main.pdf) rules this out for every index. The [Lean development](SolvedMath/Gaps.lean) derives the five possible gaps and the limiting density from the original complementary equation.

Each title opens a PDF. The notes give the source question, the result, the computations and the exact scope of the formal proof. [Verification guide](VERIFICATION.md) · [Citation records](references.bib)

| No. | Paper | Materials | Formal proof |
| --- | --- | --- | --- |
| 00 | [Gap Frequencies in a Complementary Sequence of Kimberling and Moses](papers/00-gaps/main.pdf) | [Notes](papers/00-gaps/) · [Source](papers/00-gaps/source.zip) | [Gaps](SolvedMath/Gaps.lean) |
| 01 | [The First Parity Imbalance in Words Avoiding a Single Pattern](papers/01-parity/main.pdf) | [Notes](papers/01-parity/) · [Source](papers/01-parity/source.zip) | [Parity](SolvedMath/Parity.lean) |
| 02 | [The 2-adic Valuation of Kurkov's Diagonal](papers/02-valuation/main.pdf) | [Notes](papers/02-valuation/) · [Source](papers/02-valuation/source.zip) | [Valuation](SolvedMath/Valuation.lean) |
| 03 | [A Quantitative Gap Between Second Adjacency and Laplacian Eigenvalues](papers/03-eigenvalues/main.pdf) | [Notes](papers/03-eigenvalues/) · [Source](papers/03-eigenvalues/source.zip) | [Eigenvalues](SolvedMath/Eigenvalues.lean) |
| 04 | [Coincidences Between Consecutive Shifts of a Complementary Equation](papers/04-coincidences/main.pdf) | [Notes](papers/04-coincidences/) · [Source](papers/04-coincidences/source.zip) | [Coincidences](SolvedMath/Coincidences.lean) |
| 05 | [Logarithmic Fluctuations in Weighted Complementary Sequences](papers/05-weighted/main.pdf) | [Notes](papers/05-weighted/) · [Source](papers/05-weighted/source.zip) | [Weighted](SolvedMath/Weighted.lean) |
| 06 | [A Golden-Ratio Bound for a Shifted Complementary Equation](papers/06-golden/main.pdf) | [Notes](papers/06-golden/) · [Source](papers/06-golden/source.zip) | [Golden](SolvedMath/Golden.lean) |
| 07 | [Dilation Errors in Complementary Sequences](papers/07-dilation/main.pdf) | [Notes](papers/07-dilation/) · [Source](papers/07-dilation/source.zip) | [Dilation](SolvedMath/Dilation.lean) |
| 08 | [A Dominant Root Does Not Ensure Rationality in Stanley's Coefficient Problem](papers/08-coefficients/main.pdf) | [Notes](papers/08-coefficients/) · [Source](papers/08-coefficients/source.zip) | [Coefficients](SolvedMath/Coefficients.lean) |
| 09 | [Spectral Bounds for Order and the Randić Index at Fixed Graph Radius](papers/09-radius/main.pdf) | [Notes](papers/09-radius/) · [Source](papers/09-radius/source.zip) | [Radius](SolvedMath/Radius.lean) |

## Graph theory drafts · December 14, 2026

These unsigned AI-generated drafts are separate from the ten preprints reviewed by Naitik Gupta. They have [their own Lean and Mathlib project](verified/). Historical priority and independent human review remain outstanding.

| No. | Paper | Materials | Verification |
| --- | --- | --- | --- |
| 10 | [Counting Two-Edge-Colorings Without a Monochromatic Three-Edge Star](papers/10-stars/main.pdf) | [Notes](papers/10-stars/) · [Source](papers/10-stars/source.zip) | [Sharp bound, equality, stability, growth and recurrence in Lean](verified/Stars/) |
| 11 | [Color-Avoiding Ramsey Numbers of Double Stars](papers/11-double-stars/main.pdf) | [Notes](papers/11-double-stars/) · [Source](papers/11-double-stars/source.zip) | [Limit and infinite families in Lean](verified/Ramsey/) · [Finite SAT checks](papers/11-double-stars/checks/) |
| 12 | [Pauling’s Estimate at Growing Harmonic Mean Degree](papers/12-pauling/main.pdf) | [Notes](papers/12-pauling/) · [Source](papers/12-pauling/source.zip) | [Both theorems in Lean, including the signed integral and convergence](papers/12-pauling/#proof-and-verification) |
| 13 | [The Exact Growth Constant for Two-Colorings Without Monochromatic Four-Edge Stars](papers/13-four-star/main.pdf) | [Notes](papers/13-four-star/) · [Source](papers/13-four-star/source.zip) | [Full Theorem 1 in Lean, including equality and growth](papers/13-four-star/#formal-verification) |
| 14 | [Edge Colorings Avoiding a Monochromatic Star in Two Asymptotic Regimes](papers/14-star-asymptotics/main.pdf) | [Notes](papers/14-star-asymptotics/) · [Source](papers/14-star-asymptotics/source.zip) | [Full fixed-color theorem and growing-color lower bound in Lean](papers/14-star-asymptotics/#formal-verification) |

## Scope and prior work

The collection includes proposed solutions, refinements and counterexamples. These are preprints. The literature searches cannot rule out earlier work. No journal peer review is claimed.

- Theorem 1 in [00](papers/00-gaps/) and the binary criterion in [01](papers/01-parity/) have Lean proofs starting from their definitions. For papers 02–09 the formalizations cover parts of the argument. Some results require hypotheses established in the text.
- [03](calculus/) proves the exponential bound over the reals assuming the paper’s two spectral estimates. The supplementary Lean proof follows the integral and derivative argument in Section 4.
- [05](papers/05-weighted/) covers the weighted rows in the two source tables. Positivity for arbitrary longer shifts remains open. [06](papers/06-golden/) treats unit weights for every positive shift.
- [08](papers/08-coefficients/) builds on Singh’s counterexample to Stanley’s original conjecture. [09](papers/09-radius/) credits the earlier trureturing counterexamples and studies a smaller tree and asymptotic bounds.

## Reproduce the results

Use Python 3.12 with NumPy, pdfLaTeX and Lean 4.19.0. The file `lean-toolchain` pins the Lean version. These root checks use Lean’s standard library. The [Section 4 supplement for paper 03](calculus/) has its own project with Lean and Mathlib 4.35.0. With these prerequisites installed, run the following commands from the root.

```sh
make check
make pdf
make lean
```

`make all` runs all three steps. To work on one paper, for example the parity paper, use `python3 scripts/reproduce.py all --only 1` and `lake build SolvedMath.Parity`. The [verification guide](VERIFICATION.md) describes the checks and the assumptions that remain.

For papers 12–14, run `cd verified`, `lake exe cache get` and `bash check-frontiers.sh`. See the [graph proof guide](verified/#drafts-1214) for the theorem statements and the remaining work.

## Authorship and methodology for papers 00–09

OpenAI’s ChatGPT identified the questions, searched the literature and developed the original proofs, manuscript drafts and verification programs. Naitik Gupta independently reviewed the proofs and calculations in those drafts. OpenAI Codex assisted with revision, additional checks and Lean formalization. Six AI reviewers checked the nine follow-up papers separately from the author’s review. Each paper directory describes what has been formalized.

For citations, use the relevant paper title, author and year from [references.bib](references.bib). A link to a specific Git commit identifies the exact version used.
