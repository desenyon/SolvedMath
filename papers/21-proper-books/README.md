# The proper hat guessing number of books

[Manuscript](main.pdf) · [LaTeX](main.tex) · [Sources](source.zip) · [Literature](LITERATURE.md) · [Theorems](lean/Spine/Result.lean)

Unsigned research draft for independent review. For a clique of k spine vertices joined to n independent pages, the maximum over n is 1 + ∑ᵢ₌₁ᵏ iⁱ + k² whenever k ≥ 3. The same number is attained for every sufficiently large n. In particular the three-spine answer is 42. The proof addresses Problem 7.3 of Adriaensen et al. and the associated extremal question in §9.2 of Zhai. The first n attaining the maximum is outside the claim.

## Proof guide

All modules below belong to [Spine](lean/Spine/).

| Step | Modules |
| --- | --- |
| Visibility, Hall matching and the book game | Matching, Game |
| Recursive obstruction and reuse of a color from the third coordinate | Extension, Canonical, Price |
| Projection profile and exchange at a closed box | Boxes, Profile, Exchange |
| Compression of lists of layer sizes | Cap, Adjacent, Layers |
| Projections and the minimum size of an obstruction | Rate, Fibers, Projection |
| Minimum slices, support and the large residual box | Colors, Minimum |
| Scalar bounds at the two ends of the profile | Holes, Bounds, Slopes, Window |
| Two deletions and low-dimensional checks | Cuts, Medium, Exceptions |
| The exceptional four-dimensional case and the lower bound | Four, Obstructions |
| Sharp price, strict inequality for disjoint alphabets and the exact game | Result |

[Wins](lean/Spine/Game.lean) quantifies over all injective spine assignments and every page assignment avoiding the spine. The equality condition on the spine functions hides each player's own color. In [Result](lean/Spine/Result.lean), upper holds for any number of pages. achieves supplies the winning strategy. eventual and maximum state the greatest winning palette sizes. sharp_price gives the minimum cost over deficient proper families on any sufficiently large finite palette. separated_expensive rules out even subsets of boxes with disjoint alphabets.

## Verification

With elan and Lean 4.35.0, run from this directory

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh
    sha256sum -c export-sha256.txt

For Linux hosts where bubblewrap cannot mount /run/user, the included wrapper supplies a temporary mount.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [audit](lean/audit.txt) prints definitions and checks 174 named theorems. The [local replay](lean/local-replay.txt) covers 27 modules. All [six kernel checks](lean/external.txt) accepted the exported dependencies. The reported axioms are propositional extensionality, classical choice and quotient soundness. Two separate builds produced identical exports. Declaration counts can vary by checker. The finite inequalities use Lean kernel reduction.

Run **python3 check.py** from this directory to repeat the [independent finite tests](checks.txt). These tests do not supply any proof inputs. Build the manuscript with pdfLaTeX twice. The second disclosure sentence is disabled pending independent human review.
