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

## Verification record

[GitHub Actions run 49232602978](https://github.com/desenyon/SolvedMath/actions/runs/49232602978) replayed the [reviewed revision](https://github.com/desenyon/SolvedMath/tree/100527bf73b28a120a77c632deda8a42c28923d9/calculus) in Lake’s sandbox. All six kernels accepted the proof. [Selected log lines](sandboxed-run.txt) preserve the results. The [axiom audit](axioms.txt) includes 13 theorem declarations with helpers.

### Why the gap estimate matters

As a control, deleting the gap hypothesis from the last target in a disposable copy caused a statement mismatch. That checks the comparison procedure. There is also a mathematical reason to keep the hypothesis. Take $\lambda=9$ and $\mu=10$. Equation (1) holds with equality, yet

$$
2^{\sqrt{10}} < 2^{19/6} < 9.
$$

The first inequality follows from $360<361$, and the second from $2^{19}=524288<531441=9^6$. This pair of numbers tests the scalar implication. No graph with these eigenvalues is asserted.

<details>
<summary>Lean check of the scalar example, separate from the nine targets</summary>

After building the solution, save the following as `Example.lean` in this directory and run `lake env lean Example.lean`.

```lean
import ExponentialBound
open Real
theorem ceiling_alone_not_enough :
    (⌈(9 : ℝ)⌉₊ : ℝ) + 1 ≤ 10 ∧ (2 : ℝ) ^ √10 < 9 := by
  constructor
  · norm_num
  · have hs : √(10 : ℝ) < 19 / 6 := by
      apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 19/6)).2
      norm_num
    calc
      (2 : ℝ) ^ √10 < (2 : ℝ) ^ ((19 : ℝ) / 6) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs
      _ < (9 : ℝ) := by
        apply lt_of_pow_lt_pow_left₀ 6 (by norm_num)
        rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
#print axioms ceiling_alone_not_enough
```

</details>

## Reproduction

From the repository root on Linux with the pinned Lean toolchain and bubblewrap, run

```sh
cd calculus
bash check.sh
```

The [configuration](comparator.json) lists nine named targets. The challenge imports only Mathlib modules. It contains deliberate placeholders for the statements under comparison. The solution file contains the proofs, with no placeholders. The [audit](Audit.lean) checks all solution theorem dependencies, including generated helpers. The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [Diderot paper](https://projectdiderot.com/papers/8491b3e5-906f-43fe-b777-b4a0576776eb) remains at manuscript version 1. The original Formal Verification entry links to the integer proof. The entry marked v2 links to the nine calculus targets above. The scalar example is a separate check outside both entries.
