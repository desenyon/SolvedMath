# Pauling's estimate at growing harmonic mean degree

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Diagnostics](verification.txt)

## Question and proposed solution

In an Eulerian orientation of a graph, every vertex has as many incoming as outgoing edges. Pauling's estimate treats the balance events at different vertices as independent. How far can the resulting estimate for the logarithm of the count per vertex be from the truth?

[Isaev, McKay and Zhang, Conjecture 2.2](https://arxiv.org/pdf/2409.04989) predict a vanishing error as the harmonic mean degree $h$ tends to infinity. [Hasheminezhad, Isaev, McKay and Zhang, Theorem 2.1](https://arxiv.org/pdf/2509.20671) treat regular graphs under a condition on short closed trails. Theorem 1 here proposes a quantitative solution for all simple graphs with positive even degrees, including disconnected graphs.

$$
0\le \rho(G)-\widehat\rho(G)
\le \frac1n\sum_i\frac{\log d_i+C}{d_i}
\le \frac{\log h+C}{h}.
$$

Complete graphs of odd order show that the coefficient 1 on the logarithm is necessary. Section 7 compares the count to Schrijver's conjectured upper bound. It leaves a factor $\exp(C'\sum_i1/d_i)$, so the exact finite conjecture is still separate.

## Proof and verification

The Fourier integral is estimated one vertex at a time after adding a diagonal term $1/d_i$. Even when the center of the resulting Gaussian moves off the embedded torus, Lemma 3 controls its mass. Eliminating vertices in increasing degree order lets us use the determinant bound on each initial principal submatrix. Summing these bounds with decreasing weights keeps the accumulated error from changing the leading coefficient.

**Theorems 1 and 2 are proved in Lean.** The [finite bound and limit](../../verified/Frontiers/Pauling.lean) take the graph, degree and growth hypotheses from Theorem 1. The constant is $49165/8$. The formal proof obtains the binary integral bound as `Ice.integral_binary`. The older implication `Ice.pauling_of_integral` is an intermediate step.

| Step | What Lean checks |
| --- | --- |
| Orientation count and lower bound | [Orientation](../../verified/Frontiers/Orientation.lean) identifies outgoing edges and the exact entropy identity. [Balance](../../verified/Frontiers/Balance.lean) and [Incidence](../../verified/Frontiers/Incidence.lean) give a Walsh expansion with nonnegative surviving terms. The paper also gives the pairing argument. |
| Fourier reduction | [Torus](../../verified/Frontiers/Torus.lean) and [Profiles](../../verified/Frontiers/Profiles.lean) extract coefficients on circles of period one, in turns. [Kernel](../../verified/Frontiers/Kernel.lean) majorizes the modulus by an exponential. |
| Lemma 3 | [Circle moments](../../verified/Frontiers/CircleMoment.lean), [series](../../verified/Frontiers/ChordSeries.lean) and [Site](../../verified/Frontiers/Site.lean) prove the bound for one circle at every complex center. [Phase](../../verified/Frontiers/Phase.lean) eliminates colors by variance decomposition and convexity. [Projection](../../verified/Frontiers/Projection.lean) treats arbitrary targets. [PinnedSite](../../verified/Frontiers/PinnedSite.lean) restores the paper's normalization with one fixed phase. Appendix A follows these proofs. |
| Lemma 4 | [Positive](../../verified/Frontiers/Positive.lean) and [Principal](../../verified/Frontiers/Principal.lean) prove positive definiteness and the signed determinant bound on every induced vertex set with original degrees. |
| Successive integrations | [Minor](../../verified/Frontiers/Minor.lean) tracks Schur complements through principal determinants. [Prefix](../../verified/Frontiers/Prefix.lean) controls the accumulated loss. [Squares](../../verified/Frontiers/Squares.lean), [Integrate](../../verified/Frontiers/Integrate.lean) and [Eliminate](../../verified/Frontiers/Eliminate.lean) perform the paired real and imaginary updates in increasing original degree order. |
| Theorem 2 and Section 6 | [GraphEnergy](../../verified/Frontiers/GraphEnergy.lean) identifies the graph quadratic form. [SignedIntegral](../../verified/Frontiers/SignedIntegral.lean) treats every sign assignment. [Gauge](../../verified/Frontiers/Gauge.lean) removes the redundant angle at each vertex in `Ice.theorem_two`. [Colored](../../verified/Frontiers/Colored.lean) proves `Palette.prescribed` for the actual profile probability. |
| Theorem 1 | [Wallis](../../verified/Frontiers/Wallis.lean) replaces the Stirling estimate for the central binomial coefficient. `Ice.pauling` gives the lower, vertexwise and harmonic mean bounds, and `Ice.pauling_limit` handles sequences of varying graph orders. |

**Tournament comparison.** [Tournament](../../verified/Frontiers/Tournament.lean) defines the count using a complete graph on a finite vertex type. `Ice.comparison` assumes the uniform one-sided tournament estimate `Ice.TournamentInput A` from Section 7. The published tournament asymptotic used to obtain that input and the separate sharpness calculation are outside Lean. Neither main theorem uses this input.

[check.py](check.py) requires NumPy. It tests 56,306 signed adjacency matrices without isolated vertices through order five, including every sorted prefix and comparison with the unsigned pivots. These are floating-point checks. An exact dynamic program separately checks the lower bound on the 772 labeled simple positive even-degree graphs through order six.

## Reproduction

From this paper's directory, run the following with assertions enabled. Use Python 3.10 or later and pdfLaTeX with the packages in [main.tex](main.tex).

```sh
python3 check.py > actual.txt && diff -u verification.txt actual.txt
for pass in 1 2 3; do pdflatex -no-shell-escape -halt-on-error main.tex || exit 1; done
cd ../../verified
lake exe cache get
bash check-frontiers.sh
```

The [transcript](../../verified/frontiers-audit.txt) gives the actual hypotheses and axiom dependencies. The scripts in each paper are independent checks. This unsigned AI-generated research draft has had no independent human review. Historical priority is unconfirmed.
