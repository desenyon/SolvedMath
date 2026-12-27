# Sharp powers in Lieb’s permanent inequality

[Manuscript](main.pdf) · [Source archive](source.zip) · [Literature and scope](LITERATURE.md)

For a correlation matrix with two diagonal blocks A and C and a rectangular block B, how small can the difference per H − per A per C be relative to the size of B?

The table gives the **smallest power** of the Frobenius norm of B for which one positive lower-bound constant works for every matrix of those sizes. Singular matrices are included.

| Field | Block sizes | Smallest power |
|---|---|---|
| Real | p, q ≥ 2 | 4 |
| Complex | p, q ≥ 1 | 2 max(p, q) |

The real bound answers [Conjecture 7.4](https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/versions/v1/). The complex bound supplies the converse to the obstruction in Theorem 1.4(a). Both use the same argument. Best constants remain outside the scope. Human review and priority assessment are pending.

## Proof guide

Start with [LiebPower.lean](lean/LiebPower.lean). The definition **threshold** combines a uniform bound with a counterexample to every smaller nonnegative real power. The two final statements are **real_threshold** and **complex_threshold**. For the lower bounds alone, see **real_quartic** and **complex_power**. The [printed signatures](lean/audit.txt) include the key definitions. In the code **mass** means the squared Frobenius norm.

1. [Exchange](lean/M/Exchange.lean) keeps one exchange of a pair of tensor slots. The sum of its contributions is the squared norm of the contraction of the two flattened symmetric tensors. The [reflection](lean/M/Reflect.lean) and [permutation](lean/M/Partition.lean) arguments show why discarding other terms is allowed.
2. [Witness](lean/M/Witness.lean) finds a bounded point where every linear factor has absolute value at least one. [Polar](lean/M/Polar.lean) bounds a difference of products by changing a single slot at a time. [Powers](lean/M/Powers.lean) and [Real](lean/M/Real.lean) give the two directional bounds.
3. [Basis](lean/M/Basis.lean) diagonalizes one column Gram matrix. [Combine](lean/M/Combine.lean) applies both directional estimates to the same column. [Transfer](lean/M/Transfer.lean) checks positivity of the constant and passes to the original matrix.
4. [Orbit](lean/M/Orbit.lean) and [Upper](lean/M/Upper.lean) prove cancellation of low powers of the coupling parameter. [Frames](lean/M/Frames.lean) constructs unit Gram rows. [Obstruction](lean/M/Obstruction.lean) handles arbitrary smaller real exponents and the exchange of the two blocks. [Phases](lean/M/Phases.lean) supplies the real signs and complex roots of unity.

## Verification

From this directory with elan, Lean 4.35.0 and the Mathlib cache available, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh
    sha256sum -c export-sha256.txt
    python3 traceExport.py .lake/full-closure.ndjson

On Linux systems where bubblewrap needs /run/user created in its sandbox, run the external step with the included wrapper.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [axiom audit](lean/audit.txt) checks 93 named theorems. The [local replay](lean/local-replay.txt) covers 21 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. Rebuilding in a second directory with the same pinned dependencies gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** from the manuscript directory runs [exact sample checks](checks.txt) using the Python standard library. It evaluates both sharpness families using permanent expansion by subsets and exact cyclotomic arithmetic. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
