# SolvedMath

Naitik Gupta reviewed the first ten preprints. The five graph theory drafts are unsigned and AI-generated. Independent review and historical priority remain outstanding for those drafts.

## Publication status

Checked December 14, 2026. The left column links to public preprint records. The right column lists drafts without a confirmed public record on either service. Each title opens the repository PDF. The [verification guide](VERIFICATION.md) describes which claims Lean proves and where additional assumptions or computations enter.

| Published on Zenodo or Project Diderot | No confirmed Zenodo or Diderot publication |
| --- | --- |
| **00** [Gap Frequencies in a Complementary Sequence of Kimberling and Moses](papers/00-gaps/main.pdf)<br>[Zenodo](https://zenodo.org/records/25172515) · [Notes](papers/00-gaps/) · [Source](papers/00-gaps/source.zip) · [Gaps](SolvedMath/Gaps.lean) | **10** [Counting Two-Edge-Colorings Without a Monochromatic Three-Edge Star](papers/10-stars/main.pdf)<br>[Notes](papers/10-stars/) · [Source](papers/10-stars/source.zip) · [Sharp bound, equality, stability, growth and recurrence in Lean](verified/Stars/) |
| **01** [The First Parity Imbalance in Words Avoiding a Single Pattern](papers/01-parity/main.pdf)<br>[Zenodo](https://zenodo.org/records/25174936) · [Notes](papers/01-parity/) · [Source](papers/01-parity/source.zip) · [Parity](SolvedMath/Parity.lean) | **11** [Color-Avoiding Ramsey Numbers of Double Stars](papers/11-double-stars/main.pdf)<br>[Notes](papers/11-double-stars/) · [Source](papers/11-double-stars/source.zip) · [Limit and infinite families in Lean](verified/Ramsey/) · [Finite SAT checks](papers/11-double-stars/checks/) |
| **02** [The 2-adic Valuation of Kurkov's Diagonal](papers/02-valuation/main.pdf)<br>[Diderot](https://projectdiderot.com/papers/ac9fd16e-807b-494e-9249-fa3bb4082444) · [Notes](papers/02-valuation/) · [Source](papers/02-valuation/source.zip) · [Valuation](SolvedMath/Valuation.lean) | **12** [Pauling’s Estimate at Growing Harmonic Mean Degree](papers/12-pauling/main.pdf)<br>[Notes](papers/12-pauling/) · [Source](papers/12-pauling/source.zip) · [Both theorems in Lean, including the signed integral and convergence](papers/12-pauling/#proof-and-verification) |
| **03** [A Quantitative Gap Between Second Adjacency and Laplacian Eigenvalues](papers/03-eigenvalues/main.pdf)<br>[Diderot](https://projectdiderot.com/papers/8491b3e5-906f-43fe-b777-b4a0576776eb) · [Notes](papers/03-eigenvalues/) · [Source](papers/03-eigenvalues/source.zip) · [Eigenvalues](SolvedMath/Eigenvalues.lean) | **13** [The Exact Growth Constant for Two-Colorings Without Monochromatic Four-Edge Stars](papers/13-four-star/main.pdf)<br>[Notes](papers/13-four-star/) · [Source](papers/13-four-star/source.zip) · [Full Theorem 1 in Lean, including equality and growth](papers/13-four-star/#formal-verification) |
| **04** [Coincidences Between Consecutive Shifts of a Complementary Equation](papers/04-coincidences/main.pdf)<br>[Diderot](https://projectdiderot.com/papers/262b3f5a-0ca4-48b5-8ca7-a7fe1b67031e) · [Notes](papers/04-coincidences/) · [Source](papers/04-coincidences/source.zip) · [Coincidences](SolvedMath/Coincidences.lean) | **14** [Edge Colorings Avoiding a Monochromatic Star in Two Asymptotic Regimes](papers/14-star-asymptotics/main.pdf)<br>[Notes](papers/14-star-asymptotics/) · [Source](papers/14-star-asymptotics/source.zip) · [Full fixed-color theorem and growing-color lower bound in Lean](papers/14-star-asymptotics/#formal-verification) |
| **05** [Logarithmic Fluctuations in Weighted Complementary Sequences](papers/05-weighted/main.pdf)<br>[Diderot](https://projectdiderot.com/papers/16403007-3886-4c19-96ab-499491e4a5e0) · [Notes](papers/05-weighted/) · [Source](papers/05-weighted/source.zip) · [Weighted](SolvedMath/Weighted.lean) |  |
| **06** [A Golden-Ratio Bound for a Shifted Complementary Equation](papers/06-golden/main.pdf)<br>[Diderot](https://projectdiderot.com/papers/c64c136a-0af9-44a8-989c-bb7a35efa8b1) · [Notes](papers/06-golden/) · [Source](papers/06-golden/source.zip) · [Golden](SolvedMath/Golden.lean) |  |
| **07** [Dilation Errors in Complementary Sequences](papers/07-dilation/main.pdf)<br>[Diderot](https://projectdiderot.com/papers/9c4fa2e4-67bc-41e9-b6f1-4bbbf4d7ba6b) · [Notes](papers/07-dilation/) · [Source](papers/07-dilation/source.zip) · [Dilation](SolvedMath/Dilation.lean) |  |
| **08** [A Dominant Root Does Not Ensure Rationality in Stanley's Coefficient Problem](papers/08-coefficients/main.pdf)<br>[Diderot](https://projectdiderot.com/papers/3c392f6b-5133-475f-9e7c-71fc51136bc2) · [Notes](papers/08-coefficients/) · [Source](papers/08-coefficients/source.zip) · [Coefficients](SolvedMath/Coefficients.lean) |  |
| **09** [Spectral Bounds for Order and the Randić Index at Fixed Graph Radius](papers/09-radius/main.pdf)<br>[Diderot](https://projectdiderot.com/papers/253349e1-fa53-40ab-bb5a-a71a8f940ac4) · [Notes](papers/09-radius/) · [Source](papers/09-radius/source.zip) · [Radius](SolvedMath/Radius.lean) |  |

[Source references](references.bib) · [Lean project for the graph theory drafts](verified/) · [Verification transcript for papers 12–14](verified/frontiers-audit.txt)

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
