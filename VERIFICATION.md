# Verification guide

Each row links to the hypotheses, theorem names and limits of one Lean file. The last column links to the output of the accompanying Python programs. These programs check calculations and examples. Two papers also use finite computations inside their proofs.

| Paper | Scope of the Lean proof | Python |
| --- | --- | --- |
| [00 · Gap frequencies](papers/00-gaps/#formal-verification) | [Theorem 1, including the unique complementary solution, all five gaps and the density](SolvedMath/Gaps.lean) | [Output](papers/00-gaps/verification.txt) |
| [01 · Parity of pattern-avoiding words](papers/01-parity/#formal-verification) | [Theorem 1 and Corollary 2 for actual binary words, including sharpness](SolvedMath/Parity.lean) | [Output](papers/01-parity/verification.txt) |
| [02 · Kurkov’s diagonal](papers/02-valuation/#formal-verification) | [The residue recurrence and valuations conditional on coefficient identities](SolvedMath/Valuation.lean) | [Output](papers/02-valuation/verification.txt) |
| [03 · Second graph eigenvalues](papers/03-eigenvalues/#formal-verification) | [Integer energy, determinant and power inequalities](SolvedMath/Eigenvalues.lean) | [Output](papers/03-eigenvalues/verification.txt) |
| [04 · Coincidences of shifted sequences](papers/04-coincidences/#formal-verification) | [Counting and gaps for the explicit rows at offsets 6 and 7](SolvedMath/Coincidences.lean) | [Output](papers/04-coincidences/verification.txt) |
| [05 · Weighted complementary sequences](papers/05-weighted/#formal-verification) | [The graph certificate at $k=q=3$ and cycle bounds](SolvedMath/Weighted.lean) | [Output](papers/05-weighted/verification.txt) |
| [06 · A golden-ratio bound](papers/06-golden/#formal-verification) | [The periodic comparison, mean and oscillation bounds](SolvedMath/Golden.lean) | [Output](papers/06-golden/verification.txt) |
| [07 · Dilation errors](papers/07-dilation/#formal-verification) | [The full interval criterion assuming the block laws](SolvedMath/Dilation.lean) | [Output](papers/07-dilation/verification.txt) |
| [08 · Stanley’s coefficient problem](papers/08-coefficients/#formal-verification) | [Finite coefficient counts, local error and overlap inequalities](SolvedMath/Coefficients.lean) | [Output](papers/08-coefficients/verification.txt) |
| [09 · Order and the Randić index](papers/09-radius/#formal-verification) | [The explicit tree’s radius and eigenvector, plus arithmetic inequalities](SolvedMath/Radius.lean) | [Output](papers/09-radius/verification.txt) |

## Graph drafts 10 and 11

Use the [separate Lean and Mathlib build](verified/). The original root Makefile covers papers 00–09.

- [10](papers/10-stars/) proves the sharp bound, both directions of equality, the growth constant, quantitative stability and the recurrence for every n ≥ 494. The [31 axiom checks](verified/audit.txt) include the equivalence with the forbidden star and the characterization of all large maximizers. The separate graph enumeration is a cross-check.
- [11](papers/11-double-stars/) proves the limit, linear gap, infinite families and spanning criterion. [Twenty axiom checks](verified/ramsey-audit.txt) audit the Lean development. The exact first failure also uses a cited case and [41 externally checked refutations](papers/11-double-stars/verification.txt). The paper gives the Boolean reduction and symmetry argument.

## Graph drafts 12–14

Lean proves both main theorems of paper 12, Theorem 1 of paper 13 and Theorem 1 of paper 14. The growing-color upper bound in paper 14 and the external tournament estimate in paper 12 remain outside the complete proofs. The [audit](verified/frontiers-audit.txt) reports statements and axiom dependencies. Each directory lists the steps proved only on paper and the role of the finite checks.

| Paper | Lean coverage | Independent computations |
| --- | --- | --- |
| [12 · Pauling’s estimate](papers/12-pauling/) | [Finite entropy bounds and convergence](verified/Frontiers/Pauling.lean) and [signed integral](verified/Frontiers/Gauge.lean) for every permitted graph. Only the [tournament comparison](verified/Frontiers/Tournament.lean) uses a separate estimate. | [Signed matrices, prefixes, exact orientation counts](papers/12-pauling/verification.txt) |
| [13 · Four-edge stars](papers/13-four-star/) | [Theorem 1](verified/Frontiers/Star.lean) from the graph definitions, including the K₅,₅ equality characterization, exact maxima at orders 10n and the growth constant. | [Truth tables, rational moments and direct block count](papers/13-four-star/verification.txt) |
| [14 · Asymptotics for stars](papers/14-star-asymptotics/) | [Two-sided relative error for fixed colors](verified/Frontiers/FixedPalette.lean), [finite cube construction](verified/Frontiers/Hypercube.lean) and [growing-color lower estimate](verified/Frontiers/ManyLower.lean). The upper estimate for growing palettes remains partial. | [Permutation, penalty, incidence and hypercube checks](papers/14-star-asymptotics/verification.txt) |

Run with Python 3 and NumPy from the repository root, with Lean 4.19.0 available via elan.

```sh
set -e
for d in papers/12-pauling papers/13-four-star papers/14-star-asymptotics; do
  python3 "$d/check.py" | diff -u "$d/verification.txt" -
done
cd verified
lake exe cache get
bash check-frontiers.sh
```

## Project Diderot

[Paper 03, Section 4](calculus/) has a separate Lean and Mathlib proof of the exponential bound from the two spectral estimates. Its nine additional statements include the integral for the logarithm bound and the derivative argument for all real x ≥ 11.

The [comparison project](comparison/) covers 214 explicit Lean statements across papers 02–09. It records the scope of each partial formalization, the successful [sandboxed six-kernel run](comparison/sandboxed-run.txt), and instructions for independent replay.

## Where finite computations enter the proof

[Paper 05, Section 5](papers/05-weighted/main.pdf) uses a finite graph to determine the coefficient for two orders of the weights at $q=k=3$. The [Python program](papers/05-weighted/verify.py) checks 298 and 313 paired edges. [Weighted.lean](SolvedMath/Weighted.lean) proves the bounds for walks of arbitrary length in these graphs. Connecting the graph to the original sequence uses the preceding sections of the paper.

[Paper 06, Sections 3 and 4](papers/06-golden/main.pdf) uses [grid.py](papers/06-golden/grid.py) for a rational interval estimate and [periods.py](papers/06-golden/periods.py) for $1\le k\le1023$. The [supplementary block check](papers/06-golden/blocks.py) is separate. The Lean proof covers periodic comparison and bounds on the iterates. The grid and finite search are checked in Python.

## Reproduction

The release was checked using CPython 3.12.16, NumPy 2.3.5, pdfLaTeX and Lean 4.19.0. The ten Lean modules use `Std`. The audit also imports `Lean`. Both are included in the pinned toolchain.

### Calculations

```sh
python3 -m pip install -r requirements.txt
python3 scripts/reproduce.py check
```

Each program runs in its paper directory with assertions enabled. The runner compares its output line by line with `verification.txt`. Paper 03 uses NumPy for the additional numerical eigenvalue tests. Its exact bounds use integer or rational arithmetic. Running its verifier directly without NumPy skips the numerical tests, so the resulting output will differ from the recorded run.

### Typesetting

```sh
python3 scripts/reproduce.py pdf
```

Use TeX Live with the article class, standard AMS packages, Latin Modern, geometry, microtype, booktabs and hyperref. The bibliographies are embedded in the LaTeX files. The script makes three passes in a fresh directory for each paper with shell escape disabled. A final-pass warning, missing glyph or bad box stops the build. Read the resulting PDF and logs in `build/<paper>/`. Different TeX installations may change line breaks and PDF metadata.

### Formal proofs

```sh
lake build
lake env lean scripts/Audit.lean
```

The [audit](scripts/Audit.lean) visits the dependencies of every theorem declaration from all ten compiled modules, including generated helper lemmas. It fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. In particular, a theorem depending on `sorryAx` fails. Generated declarations contribute to the diagnostic counts, so those counts do not measure how many mathematical results are in a paper.

A successful audit checks the Lean statements as written. To see exactly which assumptions a theorem takes, open its linked source and read its signature. For instance, `kurkov_conditional` in [Valuation.lean](SolvedMath/Valuation.lean) requires coefficient identities established by the written generating-function argument. Lean verifies the deduction from those identities. The same distinction applies to the block hypotheses in [Dilation.lean](SolvedMath/Dilation.lean).

## Checks on this edition

All ten Python outputs matched. The PDFs were rebuilt from their LaTeX sources, the extracted text agreed page by page, and the page layouts were inspected. Each standalone source ZIP was opened and its contents compared with the corresponding files. The root Lean build and dependency audit passed for all ten modules. A full account of the mathematical limits appears in each paper directory.

[Return to the papers](README.md)
