# Logarithmic Fluctuations in Weighted Complementary Sequences

**Naitik Gupta** · Mathematics preprint · 2026

[Read the PDF](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Python verifier](verify.py) · [Lean](../../SolvedMath/Weighted.lean)

For $a_n=u b_n+v b_{n+k}+c$, write $q=u+v$. A finite graph determines the coefficient of logarithmic growth in the extremes of $a_n-(q+1)n$ for the parameters of Theorem 1. The coefficient is positive in all 22 weighted rows of the two source tables. Positivity for arbitrary longer shifts remains open.

**Source problem**  [Kimberling and Moses · Tables 5 and 6](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=16)

## Computational checks

22 source rows, 298 and 313 paired transitions, and both reachability certificates. [Recorded output](verification.txt)

From the [repository root](../../), run `python3 scripts/reproduce.py all --only 5`. The rebuilt PDF and output go to `build/05-weighted/`.

## Formal verification

The code in `SolvedMath/Weighted.lean` uses the namespace `SolvedMath.Weighted`. It formalizes the finite graph result in Section 5 of *Logarithmic fluctuations in weighted complementary sequences*.

### What Lean proves

- `wordCount` counts all seven-bit words without adjacent ones. The edge function constructs the four runs in the paper, drops the offset, takes seven bits and assigns the signed weight.
- `order12`, `order21` and `counts` check the available lengths, closure and all 298 and 313 instances of inequality (13) by kernel evaluation. `walkBound` sums that inequality for paired paths of any length.
- `reach12`, `reach21`, `layerSizes` and `reaches_of_mem` establish reachability of the two loop vertices from every admissible starting word. `loop12`, `loop21` and `loopOffsets` certify the attaining loops and all four offsets.
- `maxMeanOne` proves the sharp mean in integer form for both weight orders. Every nonempty closed paired walk has total weight at most its length, and a paired loop of weight one and length one is reachable.
- `shiftPairing` and `rotateCycle` prove the sign reversal from Section 3. `lowerBound` gives the matching lower bound on the weight of every closed walk.

### What remains outside Lean

The derivation of the jump graph from the sequences, the relation between cycle means and logarithmic extrema, and the bounds for other shifts remain paper proofs. The formal result gives the graph part of the calculation of λ = 1/2 when k = q = 3.

[Verification guide](../../VERIFICATION.md) · [All papers](../../README.md)
