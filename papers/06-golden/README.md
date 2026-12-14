# A Golden-Ratio Bound for a Shifted Complementary Equation

**Naitik Gupta** · Mathematics preprint · 2026

[Read the PDF](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Python verifier](verify.py) · [Lean](../../SolvedMath/Golden.lean)

For $a_n=b_n+b_{n+k}$ the maximum of $a_n-3n$ is $k+2$. Its minimum is $2+\lfloor(k+1)/\varphi\rfloor$, where $\varphi$ is the golden ratio, with one exception. At $k=4$ the minimum is four, first reached at index 20. Every integer between the two endpoints occurs.

The proof uses [grid.py](grid.py) for a rational interval bound and [periods.py](periods.py) for all 1,023 smaller shifts. The separate [block computation](blocks.py) provides a supplementary check.

**Source problem**  [Kimberling and Moses · Table 5, unit weights](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=15)

## Computational checks

The rational grid, 1,023 shifts and 3,736 period pairs counted by shift. A separate test checks 639,887 blocks. [Recorded output](verification.txt)

From the [repository root](../../), run `python3 scripts/reproduce.py all --only 6`. The rebuilt PDF and output go to `build/06-golden/`.

## Formal verification

The code in `SolvedMath/Golden.lean` uses the namespace `SolvedMath.Golden`. It proves the periodic comparison and the mean and oscillation lemma in Section 4.

### What Lean proves

- `inverseCorrect` constructs the least index with peak at least the requested height by bounded search. `twiceQ` gives the formula for the profile operator without fractions. `qPeriod`, `qDown` and `qUp` prove the period and step properties.
- `sandwich` and `transfer` prove the reversal of the bounds on the interval from 2a + k through 2b − k, assuming the counting identity and step hypotheses for the actual sequence. `overlapping` checks the interval endpoint arithmetic.
- `pieceSum`, `sumPieces` and `fSum` sum the one-, two- and three-term pieces of the inverse profile. `meanIdentity` proves the mean formula after multiplication by twice the period. The telescoping boundary term is the change in x² − x.
- `qFall` and `qRise` prove the bounds on changes over a given distance. `riseScale` iterates the two-step estimate. `constantOscillation` proves that the range of every iterate from a constant is at most 2v when k is an odd multiple of 2ᵛ. The iterates and their inverses are explicitly constructed.

### What remains outside Lean

The initial complementary construction and floor formula, the rational grid, the certificates for small shifts, the final application of the bounds and the binary automaton remain paper or Python arguments. The Lean development does not prove the full extrema theorem.

[Verification guide](../../VERIFICATION.md) · [All papers](../../README.md)
