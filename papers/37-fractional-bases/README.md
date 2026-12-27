# Sharp permanent bounds from fractional packings of bases

[Manuscript](main.pdf) · [Sources](source.zip) · [Literature and scope](LITERATURE.md) · [Proof map](proof-map.tsv)

How much of a correlation permanent can come from permutation monomials determined by a small set of positions? Take a random determining set for the family, and let $a$ bound the inclusion probability of each point. For $a\le 1/(2\cdot10^{22})$ the absolute sum is at most $\operatorname{per}(A)^{2a}$. The coefficient 2 is optimal even for regular actions at arbitrarily small positive densities.

The applications to Marcus–Minc Problem 2 and Lieb's Conjecture 42 require the stated packing hypothesis. For transitive actions one may use a single base of size $b$ with $a=b/n$. The general subgroup problems and the optimal cutoff remain outside the result.

[Peng and Wu, equation (A3)](https://github.com/zxcipo753/lieb-packet-inequalities-subgroup-reductions/blob/main/paper/sections/sec_hybrid.tex#L1161-L1170) already give the coefficient $99/25$ for uniform coverage in a much wider range. The gain here is the optimal coefficient 2 for sufficiently small densities, using an unscaled row product estimate.

## Proof guide

- [Main theorems](lean/Bases.lean) give the product of row sums, the homogeneous bound for positive semidefinite inputs, disjoint bases, restriction to subfamilies, transitive actions and characters.
- [Packing](lean/M/Pack.lean) applies weighted arithmetic–geometric means to restrictions of the permutations. [Groups](lean/M/Groups.lean) computes the frequencies of translates. [Trace](lean/M/Trace.lean) handles arbitrary finite-dimensional complex representations.
- [AllRows](lean/M/AllRows.lean) proves the row inequality by induction. [Select](lean/M/Select.lean) locates a set on which the scalar estimates are insufficient. [Remove](lean/M/Remove.lean) handles sets of size at least three. [Merge](lean/M/Merge.lean) and [Change](lean/M/Change.lean) compare the permanent and the weighted row sum when two vectors are replaced by one.
- [Floor](lean/M/Floor.lean) derives the balanced Gaussian estimate. [Loads](lean/M/Loads.lean) connects it to fourth powers of inner products. [Threshold](lean/M/Threshold.lean) supplies a sufficient power independent of the order.
- [Sharp](lean/M/Sharp.lean) gives examples at every positive even order. [Audit](lean/Audit.lean) prints definitions and checks the declarations, with the results in [audit.txt](lean/audit.txt).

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

The [axiom audit](lean/audit.txt) checks 377 named theorems. The [local replay](lean/local-replay.txt) covers 67 modules. [Six kernels](lean/external.txt) accepted the exported declarations and their dependencies. Only propositional extensionality, classical choice and quotient soundness were reported. An [independent replay](lean/external-clean.txt) checked the rebuild in a second directory with the same pinned dependencies. Both builds gave the same [export digest](lean/export-sha256.txt).

The optional command **python3 check.py** from the manuscript directory runs [exact checks on complex pair replacements and the sharpness examples](checks.txt) with Gaussian integers and rational arithmetic in the Python standard library. Lean checks all identities and inequalities independently of the script. Use three passes of pdfLaTeX to typeset the paper. The sentence about independent review remains disabled until that review has taken place.
