# How many pages does a hat guessing strategy need?

[Manuscript](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Uniform theorem](lean/Spine/Onset.lean) · [Counterexample](lean/Spine/Blocks.lean)

Unsigned research draft for independent review. Let k be the size of the spine and d the number of legal colors per page once the spine has been assigned. In the ordinary game the palette has d colors. In the proper game it has d+k. For d ≥ k and log d = o(k), the least winning page count in both games is d log(d/k) + o(d). The quantitative theorem gives explicit finite error bounds. At eight pages, two spine players cannot guarantee a proper win with eleven colors. This disproves [Zhai’s Conjecture 9.1](https://arxiv.org/abs/2607.25274v3). The exact eight-page value remains outside the claim.

## Proof guide

The project includes the library from [Paper 21](../21-proper-books/). That paper maximizes palette size over all page counts at fixed k. Here the palette is given and the spine grows. The new proof uses the matching criterion, the size bound on deficient sets and, for the counterexample, the two-spine upper bound. All are included in the verification.

| Question | Proof modules in [Spine](lean/Spine/) |
| --- | --- |
| Which colors and views are allowed? | Rules, Game, Matching |
| How can a failed matching be detected in a small part of the space? | Stars |
| Can random page guesses rule out every such failure? | Moment, Budget, Strategy |
| What can the adversary force using few colors on the pages? | Average, Shuffle, Palette, Converse |
| Where is the first win? | Necessary, Scale, Onset |
| Why does the finite formula fail? | Blocks |

The main statements are **uniform_onset**, **onset_bounds**, **eight_pages** and **conjecture_nine_one**. The Boolean in **Can** specifies proper play when true and unrestricted play when false. The first page count is an actual least element of **pageCounts**, with zero allowed. The Lean arguments use finite sums for all expectations.

## Verification

With elan and Lean 4.35.0, run from this directory

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh
    sha256sum -c export-sha256.txt

On Linux hosts where bubblewrap cannot mount /run/user, use the included wrapper for the external check.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [audit](lean/audit.txt) lists definitions and checks 237 named theorems, including 174 from the shared library. The [local replay](lean/local-replay.txt) covers 40 modules. [Six kernels](lean/external.txt) accepted the export. The only axioms reported were propositional extensionality, classical choice and quotient soundness. Two builds in distinct directories produced identical exports.

Run **python3 check.py** in this directory to repeat the [standalone checks](checks.txt). These calculations provide no proof inputs. Build the manuscript with three passes of pdfLaTeX. The second disclosure sentence is disabled pending independent human review.
