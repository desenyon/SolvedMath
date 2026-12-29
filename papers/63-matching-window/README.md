# Perfect matching counts modulo odd primes in the critical window

[Paper](main.pdf) · [TeX](main.tex) · [Source archive](source.zip) · [Literature](LITERATURE.md) · [Expanded theorem](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Take two sets of $n$ vertices and include each possible edge between them independently with probability $p_n$. Let $M_n$ count the perfect matchings. Suppose $np_n-\log n\to c$ for a real constant $c$. Fix an odd prime $q$ and write $r=\exp(-2\exp(-c))$.

| Target modulo $q$ | Limiting probability |
| --- | --- |
| Zero | $1-r+r/q$ |
| Each nonzero residue | $r/q$ |

An isolated vertex makes the count zero. The main step shows that, on graphs without isolated vertices, the difference between the probability of each residue and $1/q$ tends to zero. In particular, zero receives mass from both isolation and modular cancellation.

[Paper 62](../62-permanent-endpoint/) treats uniformity under an atom bound with diverging additive slack. Here the slack stays bounded. This answers the modular question for independent edges. The distribution of the integer count asked about by Erdős and Rényi and the model with a prescribed number of edges remain outside the theorem.

## Proof guide

Start with [Fidelity](lean/Fidelity.lean) and [Mixture](lean/Mixture.lean). The latter separates the centered estimate from the probability of no isolated vertices. The table follows the proof of the estimate from the original square down to the last rectangular subproblem.

| Step | Where to look |
| --- | --- |
| Estimate the dependence between row and column isolation | [Both sides](lean/P/BothSides.lean), [limits](lean/P/Asymptotic.lean), [mixture identity](lean/P/Mixture.lean) |
| Subtract values while retaining the union of edge supports | [Cells](lean/P/Cell.lean), [initial law](lean/P/Seed.lean), [mergers](lean/P/Fuse.lean) |
| Keep the square centered and account for a unique row rescued by the new column | [Score](lean/P/Score.lean), [exposure](lean/P/Exposure.lean), [pair](lean/P/Pair.lean), [round](lean/P/Round.lean), [first induction](lean/P/Initial.lean) |
| Add independent rows near the expected vacancy count | [Counting](lean/P/PadRec.lean), [factorial bound](lean/P/Mode.lean), [normalization](lean/P/FullCost.lean), [entry](lean/P/Entry.lean) |
| Subtract the probability of a blank column and control the number of unmerged rows | [Savings](lean/P/Savings.lean), [risk](lean/P/Risk.lean), [middle step](lean/P/Middle.lean), [drift](lean/P/PowerDrift.lean), [induction](lean/P/Induction.lean) |
| Choose the row sample and bound the remaining light rows | [Fourier estimate](lean/P/SelectCond.lean), [sample](lean/P/SampleSet.lean), [decrease](lean/P/Relief.lean), [late induction](lean/P/LateInduct.lean) |
| Restrict to heavy rows and apply the finite bound from paper 62 | [Restriction](lean/P/Trim.lean), [rescaling](lean/P/Rescale.lean), [terminal estimate](lean/P/Terminal.lean), [finite induction](lean/E/Induct.lean) |
| Match the bounds and take the limit | [Boundary](lean/P/Boundary.lean), [finite estimate](lean/P/Finite.lean), [parameter choices](lean/P/Constants.lean), [eventual inequalities](lean/P/Ready.lean) |

The [E directory](lean/E/) contains the needed parts of the earlier finite argument, including its Fourier bounds, with the parameter conditions adapted to bounded slack. This project builds independently of the other papers.

## Statement audit

The printed type of `Independent.critical_window` takes a prime greater than two, a sequence in the closed unit interval, the stated limit for a real $c$ and an arbitrary sequence of targets in the prime field. The sum ranges over every Boolean matrix. Its weight multiplies one edge or nonedge probability per cell. The count is the cardinality of the set of permutations supported by the matrix, taken in the natural numbers before reduction in the prime field. The difference from the mixture tends to zero. There is no assumption about the probability of a perfect matching, the absence of isolated vertices or any intermediate estimate.

## Verification

Use a fresh checkout on Linux with Lean 4.35.0 via Elan, Git, Bash, GNU core utilities, Python 3 and bubblewrap with user namespaces enabled. From this directory run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The [axiom audit](lean/audit.txt) covers all 816 named results. Leanchecker [replayed 184 modules](lean/local-replay.txt). The [single-root export](lean/single.txt) found every named result in the dependencies of the expanded theorem. The only axioms were propositional extensionality, classical choice and quotient soundness.

Nanoda independently accepted the [full export](lean/external.txt) and a [second export](lean/fresh.txt) after rebuilding the project in a new directory with the same pinned dependencies. The exports agreed byte for byte and each contained 26,890 theorem declarations including dependencies. The single-root export uses a different order of declarations and has its own digest.

Run `pdflatex main.tex` three times to typeset the paper. This unsigned research draft awaits independent human review.
