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

**Partial formalization.** The lower bound is unconditional for even degrees. The [upper bound and convergence](../../verified/Frontiers/EntropyBound.lean) have an explicit hypothesis, `Ice.IntegralBound G C`. This is the binary, positive-sign case of Theorem 2. The limit requires a single constant for the entire sequence of graphs.

| Step | What Lean checks |
| --- | --- |
| Orientation count | [Orientation](../../verified/Frontiers/Orientation.lean) counts choices of the tail of each edge. `Ice.tail_count` identifies outgoing edges. `Ice.entropy_identity` proves the exact logarithmic identity. |
| Lower bound | [Balance](../../verified/Frontiers/Balance.lean) proves the sign rule for the Walsh coefficients of the balance indicator. [Incidence](../../verified/Frontiers/Incidence.lean) gives the cancellation on the graph. This route proves `Ice.pauling_lower` and `Ice.entropy_lower`. The text uses pairings. |
| Integral reduction | [Torus](../../verified/Frontiers/Torus.lean) proves coefficient extraction by orthogonality on a product of circles. [Profiles](../../verified/Frontiers/Profiles.lean) specializes it to the orientation count. [Kernel](../../verified/Frontiers/Kernel.lean) bounds the resulting integral by the quadratic exponential integral with coefficient $1/8$. |
| Lemma 4 | [Entropy](../../verified/Frontiers/Entropy.lean), [Pin](../../verified/Frontiers/Pin.lean) and [Signed](../../verified/Frontiers/Signed.lean) prove the determinant estimate. [Principal](../../verified/Frontiers/Principal.lean) applies it to each induced vertex set using the original graph degrees. |
| Section 5 | `Ice.schur` checks the scalar updates. [Pivots](../../verified/Frontiers/Pivots.lean) proves `Ice.sharpLoss` assuming ordered degrees, pivot bounds and estimates on all prefixes. |
| Theorem 1 | [Wallis](../../verified/Frontiers/Wallis.lean) bounds the log difference between the Gaussian factor and the exact central probability above by $1/(2d)$. This replaces the use of Stirling in the upper bound. `Ice.pauling_of_integral` gives the inequalities with constant $C+1/2$. `Ice.limit_of_integrals` handles graph sequences of varying orders. |

**Remaining work.** Prove the uniform one-site estimate and the successive integrations, including the construction of the paired pivots and the determinant product for each prefix. These are needed to discharge the integral hypothesis. The full signed, multicolor version of Theorem 2 and the comparison with regular tournaments also remain outside Lean.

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
