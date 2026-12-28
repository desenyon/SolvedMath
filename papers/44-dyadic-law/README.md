# A dyadic local limit theorem for the permanent of a random sign matrix

[Manuscript](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Formal statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Let $X$ be uniform on the sign matrices of order $n+1$. Put $L=\lfloor\log_2(n+1)\rfloor$ and let $r$ equal one if $n+2=2^{L+1}$ and zero otherwise. Write $\operatorname{per}X=2^{n-L}(r+2Y)$. For every power of two $q$, integer $a$ and positive integer $b$ with $32b\le n$,

$$\left|q\Pr(Y\equiv a\pmod q)-1\right|\le \frac{2}{\exp(2b/q^2)-1}+\frac{qn}{2^b}.$$

The relative error tends to zero whenever $q^2/n\to0$, even with a varying target $a$. The statement is about residues of the integer permanent on its allowed lattice. Priority and human review remain open.

## Proof guide

Expose the first $n$ columns. Almost always many of the resulting cofactors are odd after dividing out the common power of two. To show this, convert matching counts into binary walks and perturb the binary matrix by outer products that preserve earlier walks. Fourier inversion on the last column then gives the relative error.

| Step | Lean files |
| --- | --- |
| Full sign ensemble, counting inequality, convergence and independent restatement | [DyadicLaw](lean/DyadicLaw.lean), [Fidelity](lean/Fidelity.lean) |
| Rank-one changes and tests of successive walk vectors | [Base](lean/D/Base.lean), [Walk](lean/D/Walk.lean), [Coins](lean/D/Coins.lean), [Inject](lean/D/Inject.lean) |
| Small Hamming weights and first dependence | [Sparse](lean/D/Sparse.lean), [Failure](lean/D/Failure.lean) |
| Matching recurrence and highest walk term | [Board](lean/D/Board.lean), [Deletion](lean/D/Deletion.lean), [Leading](lean/D/Leading.lean) |
| Factorial valuations and coefficient parity | [Val](lean/D/Val.lean), [Dyadic](lean/D/Dyadic.lean) |
| Permutation extension, cofactor expansion, parity and affine formula | [Extension](lean/D/Extension.lean), [Expand](lean/D/Expand.lean), [Offset](lean/D/Offset.lean) |
| Fourier inversion, decay and averaging | [Character](lean/D/Character.lean), [Decay](lean/D/Decay.lean), [Average](lean/D/Average.lean), [Local](lean/D/Local.lean), [Law](lean/D/Law.lean) |

## Verification

The proof uses Lean 4.35.0 and the pinned Mathlib revision. From a fresh copy on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run the following commands.

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom audit](lean/audit.txt) covers all 135 named results. The [local replay](lean/local-replay.txt) covers all 21 modules. The [single-root export](lean/single.txt) contains all 135 results in the proof of Independent.equidistribution. Nanoda checked the [full export](lean/external.txt) and the [fresh project build using the same pinned dependencies](lean/fresh.txt), including dependencies. Both exports contain 21,073 theorems and agree byte for byte. The only permitted axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex three times on main.tex. The manuscript is unsigned and awaits human review.
