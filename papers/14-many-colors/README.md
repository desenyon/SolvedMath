# Counting edge colorings without a monochromatic star as the number of colors grows

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Lean statements](lean/Many/Main.lean) · [Literature review](LITERATURE.md)

Unsigned draft for independent human review. The mathematical claims have been formalized in Lean. The priority assessment is provisional.

## Result

Fix an integer $k\ge 1$. For $q$ labeled colors, take the largest number of edge colorings of a simple graph on $n$ vertices in which each color occurs at most $k$ times at each vertex. This forbids a monochromatic star with $k+1$ edges. Let $B_{q,k}$ be the limit of the $n$th root of this maximum as $n$ tends to infinity.

$$
\log B_{q,k}=\frac{kq}{2}\log q+q\big(k\log k-k-\log(k!)\big)
+\sqrt{q}+O_k((1+\log q)^2).
$$

The coefficient of $\sqrt q$ is exactly one. The order of the host tends to infinity first. The statement covers all fixed positive caps, including proper edge colorings at $k=1$ and avoidance of the three-edge star at $k=2$.

The earlier [hypercube lower bound](https://github.com/desenyon/SolvedMath/blob/f21b989ad325fc8604176e182d0d28fb68b9b8c8/verified/Frontiers/ManyLower.lean) permits one missing occurrence in each of about $\sqrt q$ colors. The new upper bound shows that choosing a different graph or coordinating omissions cannot improve the coefficient of that term. See the [formal source history](lean/SOURCES.md).

## Proof guide

At a stage with $r$ colors left, a vertex of remaining degree $d_i$ has $kr-d_i$ unused slots. The proof counts the possible edge sets of the next color, including the effect of each neighbor's demand. Summing the losses at both ends cancels an extra factor that would change the coefficient. The cost of a shared omission is quadratic in the weight of a single omission. An induction tracks the accumulated unused capacity so that a single omission costs about $q^{-1/2}$ throughout the exposure.

| Manuscript | Lean entry points |
| --- | --- |
| Definitions, maxima and limit in graph order | [Host](lean/Many/Host.lean), [Star](lean/Many/Star.lean), [Growth](lean/Many/Growth.lean) |
| Lemma 2, one color with given degrees | [Scalar](lean/Many/Scalar.lean), [Network](lean/Many/Network.lean), [Factor](lean/Many/Factor.lean) |
| Lemma 3, loss at both ends | [Profile](lean/Many/Profile.lean) |
| Lemma 4, adjacent omissions | [Interaction](lean/Many/Interaction.lean), [Partition](lean/Many/Partition.lean) |
| Lemma 5 and upper bound | [Step](lean/Many/Step.lean), [Colors](lean/Many/Colors.lean), [Schedule](lean/Many/Schedule.lean), [Cost](lean/Many/Cost.lean) |
| Hypercube and lower bound | [Cube](lean/Many/Cube.lean), [Stirling](lean/Many/Stirling.lean), [Lower](lean/Many/Lower.lean) |
| Equation (2), Theorem 1 and normalized limit | [Main](lean/Many/Main.lean) |

## Verification

Use the separate Lake project in this directory with elan and the pinned Lean and Mathlib versions. Run the commands below from the manuscript directory.

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh

The [audit](lean/audit.txt) covers 384 local declarations, including 292 theorem declarations in 17 modules. It traverses 42,640 declarations in total and permits only propositional extensionality, classical choice and quotient soundness. The [local kernel replay](lean/local-replay.txt) runs one module at a time. Lake may suggest adopting the new module syntax when it builds the existing-style imports.

The [external check](lean/external.sh) exports 13 named statements with their transitive dependencies, including the star equivalence, both limits, the upper and lower bounds, and the error estimate. [Checker output](lean/external.txt) records the kernels used on this export. The local replay and audit cover generated helpers as well. Neither process checks historical priority, prose or human review.

For the separate numerical test, run **python3 check.py** from the manuscript directory. The [output](checks.txt) lists the order, number of labeled graphs and number of realizable degree profiles summed over those graphs. The tests cover 51,423 graph and profile pairs through order five. These floating-point diagnostics are independent of the formal proof.

Build the review copy with two runs of pdfLaTeX on [main.tex](main.tex). The independent-review sentence is disabled pending actual review.

The external replay used the six checkers bundled with Lean 4.35.0. Their declaration totals differ because the export tools account for primitive operations differently.

On Linux hosts where bubblewrap reports that it cannot mount /run/user, run the following from the Lean project directory. The included wrapper adds a private temporary filesystem at /run before Lake mounts /run/user.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh
