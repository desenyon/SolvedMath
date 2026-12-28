# A sharp rank threshold for sign matrices with zero permanent

[Manuscript](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Formal statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Write $n+1=2^a q$ with $q$ odd. For $q\ge3$, sign matrices with zero permanent exist at every rank from $2^a+1$ to $n$. This is the sharp uniform threshold for each $a$. At every order whose binary expansion has exactly one zero, these are all the possible ranks. A nonsingular example exists exactly when $n+1$ is not a power of two.

## Proof guide

A perfect matching selects the first singleton column assigned to a lower row. Rotating at this column reverses the sign of the matching, and the last such column in the image identifies the rotation. This leaves enough freedom in the lower rows to prescribe rank. The obstruction uses the parity of subpermanents of a normalized matrix.

| Step | Lean files |
| --- | --- |
| Literal row formula, span dimension and determinant | [Fidelity](lean/Fidelity.lean), [ZeroRank](lean/ZeroRank.lean), [Base](lean/Z/Base.lean) |
| The sign matrix, rotations and product of signs | [Frame](lean/Z/Frame.lean), [Rotation](lean/Z/Rotation.lean), [Phase](lean/Z/Phase.lean) |
| The bijection and cancellation | [Anchor](lean/Z/Anchor.lean), [Cancel](lean/Z/Cancel.lean) |
| Binary circulants of every required rank | [Masks](lean/Z/Masks.lean), [Circle](lean/Z/Circle.lean) |
| Lower rows and rank selection | [Rank](lean/Z/Rank.lean), [Core](lean/Z/Core.lean), [Slots](lean/Z/Slots.lean) |
| Sign normalization, permutation fibers, factorial valuations and obstruction | [Normalize](lean/Z/Normalize.lean), [Fiber](lean/Z/Fiber.lean), [Valuation](lean/Z/Valuation.lean), [Parity](lean/Z/Parity.lean) |

## Verification

The proof uses Lean 4.35.0 and the pinned Mathlib revision. From a fresh copy on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run the following commands.

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom audit](lean/audit.txt) covers all 70 named results. The [local replay](lean/local-replay.txt) covers all 17 modules. The [single-root export](lean/single.txt) contains all 70 results in the proof of Independent.sharp. Nanoda checked the [full export](lean/external.txt) and the [fresh build](lean/fresh.txt), including dependencies. Both exports contain 14,921 theorems and agree byte for byte. The only permitted axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex three times on main.tex. The manuscript is unsigned and awaits human review.
