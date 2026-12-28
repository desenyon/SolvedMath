# The probability of deficient permanental rank over finite fields

[Manuscript](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Formal statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

For a uniform $n$ by $m$ matrix over a fixed finite field of odd order $q$, the probability that all maximal permanents vanish is $\Theta_q(mq^{-n})$ throughout $1\le m<n$. For a square matrix of order $n\ge 2$, the absolute error from $1/q$ at each permanent value is $\Theta_q(nq^{-n})$. The constants may depend on the field. These estimates leave the leading constants open.

## Proof guide

A zero column gives the right scale for the lower bound. The upper bound requires separate arguments at the two ends of the range. At width $n-1$, the proof uses bilinear forms from column deletions and a trilinear form from a pair of deletions. For large differences between height and width, adding two rows together gives an extra quadratic constraint. The proof combines these arguments by induction on the height.

| Step | Lean files |
| --- | --- |
| Matrix counts, permutation sums and the two bounds | [SharpOrder](lean/SharpOrder.lean), [Fidelity](lean/Fidelity.lean) |
| Basic identities and the square distribution | [Base](lean/E/Base.lean), [Mean](lean/E/Mean.lean), [Law](lean/E/Law.lean) |
| Appending columns, deletion vectors and collision bounds | [Volume](lean/E/Volume.lean), [Fibers](lean/E/Fibers.lean), [Collision](lean/E/Collision.lean), [Profile](lean/E/Profile.lean), [Empty](lean/E/Empty.lean), [Match](lean/E/Match.lean), [Recursive](lean/E/Recursive.lean) |
| The preliminary exponential bound from [manuscript 45](../45-sharp-exponent/) | [Score](lean/E/Score.lean), [Triple](lean/E/Triple.lean), [Erase](lean/E/Erase.lean), [Sparse](lean/E/Sparse.lean), [Start](lean/E/Start.lean), [Params](lean/E/Params.lean), [Induct](lean/E/Induct.lean) |
| Quadratic averages and the pivot identity | [Polar](lean/E/Polar.lean), [Pivot](lean/E/Pivot.lean) |
| Common factor for a family of bilinear forms | [Cubic](lean/E/Cubic.lean), [Wing](lean/E/Wing.lean), [Shared](lean/E/Shared.lean) |
| From a common factor to a sparse relation | [Spread](lean/E/Spread.lean), [Transport](lean/E/Transport.lean), [Typical](lean/E/Typical.lean), [Join](lean/E/Join.lean), [Deck](lean/E/Deck.lean), [Weak](lean/E/Weak.lean) |
| Conditioning on rows and counting sparse relations | [Fixed](lean/E/Fixed.lean), [TwoRows](lean/E/TwoRows.lean), [Relation](lean/E/Relation.lean), [Entropy](lean/E/Entropy.lean), [UnionBound](lean/E/UnionBound.lean), [Small](lean/E/Small.lean), [Charge](lean/E/Charge.lean) |
| Strict improvement for one excess row | [Strict](lean/E/Strict.lean), [High](lean/E/High.lean) |
| Adding two rows for large differences in dimensions | [Dual](lean/E/Dual.lean), [Double](lean/E/Double.lean), [Alone](lean/E/Alone.lean), [TailStep](lean/E/TailStep.lean) |
| Induction over all sizes and the lower bound | [Scale](lean/E/Scale.lean), [Barrier](lean/E/Barrier.lean), [Closing](lean/E/Closing.lean), [Upper](lean/E/Upper.lean), [Lower](lean/E/Lower.lean) |

## Statement audit

The theorem `Independent.sharp_order` uses arbitrary finite fields with $2\ne0$. Its first count ranges over all $n$ by $m$ matrices. Each injection of the $m$ row positions into the $n$ rows selects a maximal minor. The condition tests all injections inside the filter, so repeated orderings do not multiply the matrix count. The denominator is $q^{nm}$. The second count tests the square permutation sum against a freely chosen field element and divides by $q^{n^2}$. The upper constant precedes both size quantifiers and the choice of target. The lower constants are $1/2$ and $1/(4q)$ respectively.

The proof uses arrays stored by column. `Expo.rect_count` proves the change of indexing, and the final theorem checks the orientation of each permutation sum by transposition. The empty width has failure probability zero. The square bound starts at two because a single uniform entry has zero error.

## Verification

The proof uses Lean 4.35.0 with the pinned Mathlib revision. In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom report](lean/audit.txt) covers all 283 named results. Leanchecker [replayed all 48 project modules](lean/local-replay.txt). The [export with one root](lean/single.txt) contains all 283 results in the dependency closure of `Independent.sharp_order`. Nanoda checked the [full export](lean/external.txt) and the [export from a fresh project build](lean/fresh.txt) with the same pinned dependencies. Both contain 11,929 theorems including dependencies and agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex three times on main.tex to typeset the manuscript. This unsigned draft awaits human review.
