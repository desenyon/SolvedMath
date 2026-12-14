# A calculus proof of the exponential bound

[Paper 03, Section 4](../papers/03-eigenvalues/main.pdf) · [Diderot v1](https://projectdiderot.com/papers/8491b3e5-906f-43fe-b777-b4a0576776eb) · [Formal statements](Challenge.lean) · [Proofs](ExponentialBound.lean) · [Axiom audit](axioms.txt)

The [final theorem](ExponentialBound.lean#L141) proves $\lambda \le 2^{\sqrt{\mu}}$ for real numbers under the two spectral estimates used by the paper. In the Lean code, `l` denotes $\lambda$ and $k=\lceil\lambda\rceil$ when $\lambda>0$. The variables stand for the second adjacency and Laplacian eigenvalues in the application.

The first hypothesis is equation (1), $\mu\ge k+1$ for $\lambda>0$. The second is the first implication of Theorem 1. When $k\ge 3$ and $\lambda>k-1/(2k)$, it gives $\mu\ge k+1+1/(2k)$. Deriving these estimates from a graph remains outside this development.

## Following the manuscript

| Part of the argument | Statement | Proof |
| --- | --- | --- |
| Integrate the tangent $4/3-4t/9$ below $1/t$ on $[1,2]$ to obtain $\log 2>2/3$ | [tangent_log_two](Challenge.lean#L18) | [Integral](ExponentialBound.lean#L26) |
| Differentiate $\sqrt{x+1}\log 2-\log x$ | [log_ratio_derivative](Challenge.lean#L20) | [Derivative](ExponentialBound.lean#L48) |
| Prove positivity for $x\ge 11$ using $x^2>9(x+1)$ | [log_ratio_slope_pos](Challenge.lean#L24) | [Sign](ExponentialBound.lean#L57) |
| Deduce strict increase of $2^{\sqrt{x+1}}/x$ on the entire real interval | [ratio_strictMono](Challenge.lean#L27) | [Monotonicity](ExponentialBound.lean#L67) |
| Convert rational witnesses into real powers using positive denominators | [rational_bound](Challenge.lean#L30) | [Conversion](ExponentialBound.lean#L87) |
| Start at $x=11$ using $45/13$ | [real_tail](Challenge.lean#L34) | [Real tail](ExponentialBound.lean#L101) |
| Check the other ordinary ceilings | [ordinary_bound](Challenge.lean#L36) | [Finite cases](ExponentialBound.lean#L110) |
| Check both comparisons for each of 9 and 10 | [exceptional_bounds](Challenge.lean#L39) | [Table](ExponentialBound.lean#L127) |
| Split at $k-1/(2k)$ and conclude the exponential bound | [exponential_bound](Challenge.lean#L43) | [Conclusion](ExponentialBound.lean#L141) |

The rational witnesses are the same as in the paper. The Lean comparison lemmas use the weak inequalities needed for the conclusion. The [original integer development](../comparison/P03/) also checks the strict rational comparisons. The calculus proof is independent of that development and does not import it.

## Reproduction

From the repository root on Linux with the pinned Lean toolchain and bubblewrap, run

```sh
cd calculus
bash check.sh
```

The [configuration](comparator.json) lists nine named targets. The challenge imports only Mathlib modules. It contains deliberate placeholders for the statements under comparison. The solution file contains the proofs, with no placeholders. The [audit](Audit.lean) checks all solution theorem dependencies, including generated helpers. The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The original public certificate links to the earlier integer proof. This supplement adds machine-checked mathematics without changing the manuscript or extending that human attestation.
