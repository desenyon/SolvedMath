# Universality of the permanent over finite fields of odd order

[Manuscript](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Formal statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

For an $n\times n$ matrix with independent entries of any fixed nonconstant law on an odd prime field, the permanent converges in distribution to the uniform law. This includes biased two-point laws. Over an odd extension field the same holds if the support has at least two points and lies in no affine copy of a proper subfield.

The theorem also covers independent entries whose laws vary by position and with the order. It requires a common set of differences with a fixed positive overlap bound and a field generation condition. See Theorem 1 for the quantifiers. The conclusion gives a strict answer to the comparison in [Hunter, Kwan and Sauermann, p. 3](https://arxiv.org/pdf/2603.15856v1#page=3).

## Proof guide

The argument controls all maximal minors at once. An orthogonality estimate gives approximate translation invariance in most input directions. A quadratic identity for the permanent forces a strict loss in a collision bound. Merging two rows and descending through additive subgroups transfers this estimate to the cofactors of the square matrix.

| Step | Lean files |
| --- | --- |
| Actual matrix probabilities, iid reduction, product limit | [Fidelity](lean/Fidelity.lean), [Universality](lean/Universality.lean) |
| Permanent identities, indicators and finite probability | [Base](lean/E/Base.lean), [Mean](lean/E/Mean.lean), [Dist](lean/E/Dist.lean) |
| Orthogonality, overlap and product laws | [Bessel](lean/E/Bessel.lean), [Mix](lean/E/Mix.lean), [Product](lean/E/Product.lean) |
| The extension bound and the quadratic obstruction | [Fiber](lean/E/Fiber.lean), [Features](lean/E/Features.lean) |
| Four translates and the collision bound | [Packing](lean/E/Packing.lean), [Count](lean/E/Count.lean), [Local](lean/E/Local.lean) |
| Row differences and the zero-minor recurrence | [Merge](lean/E/Merge.lean), [Recurrence](lean/E/Recurrence.lean), [Decay](lean/E/Decay.lean) |
| Subgroups and simultaneous control of minors | [Groups](lean/E/Groups.lean), [Compress](lean/E/Compress.lean), [Lift](lean/E/Lift.lean), [Rectangle](lean/E/Rectangle.lean) |
| Cofactors, approximate periods and the square law | [Cofactor](lean/E/Cofactor.lean), [Periods](lean/E/Periods.lean), [Exceptions](lean/E/Exceptions.lean), [Square](lean/E/Square.lean) |

## Statement audit

The independent statement expands the permanent as a sum over permutations and sums the product of the entry weights over all matrices with that value. Transpose invariance connects this convention to Mathlib. All weights are nonnegative and normalized individually. The order threshold precedes the quantifiers over entry laws and targets. The iid conclusion permits any sequence of targets. The final conjunct proves existence of the comparison product limit and the strict inequality. No external random-matrix theorem enters the proof.

## Verification

The proof uses Lean 4.35.0 and the pinned Mathlib revision. From a fresh copy on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run the following commands.

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom audit](lean/audit.txt) covers all 157 named results. The [local replay](lean/local-replay.txt) covers all 24 modules. The [single-root export](lean/single.txt) contains all 157 results in the proof of Independent.universality. Nanoda checked the [full export](lean/external.txt) and the [fresh project build using the same pinned dependencies](lean/fresh.txt), including dependencies. Both exports contain 10,511 theorems and agree byte for byte. The only permitted axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex three times on main.tex. The manuscript is unsigned and awaits human review.
