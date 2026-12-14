# Lean proofs for the graph theory drafts

This directory is a separate Lake project. Lean 4.19.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json) are pinned. From the repository root, with elan installed, run

```sh
cd verified
lake exe cache get
bash check.sh
```

The script scans the sources for proof holes and declared axioms, builds Stars and Ramsey and replays their audits. The comparisons against the saved transcripts check the printed definitions, theorem statements and axiom dependencies. For a fresh project build, start in a clean checkout. Mathlib's compiled cache can be reused.

| Draft | Imports | Audit command from this directory | Reference output |
| --- | --- | --- | --- |
| [10, edge colorings](../papers/10-stars/) | [Stars.lean](Stars.lean) | `lake env lean Audit.lean` | [audit.txt](audit.txt) |
| [11, double stars](../papers/11-double-stars/) | [Ramsey.lean](Ramsey.lean) | `lake env lean RamseyAudit.lean` | [ramsey-audit.txt](ramsey-audit.txt) |

All audited results depend only on propositional extensionality, classical choice and quotient soundness. Small fixed colorings use kernel reduction. None of these proofs depends on an external enumeration or SAT result.

For paper 10 the 31 audited declarations cover the star condition, the sharp bound and growth constant, quantitative stability, the equality characterization, and the recurrence and structure of maximizers for n + 6 ≥ 500. The [proof guide](../papers/10-stars/) maps the argument to individual modules. The recurrence gives a sufficient threshold. The final pass of `Audit.lean` also checks the dependencies of all 298 theorem declarations across the 29 Stars proof modules, including generated helpers. For 11 it includes the large balanced cases, explicit infinite families, the scaling theorem, existence of the limit and its bounds. The small positive cases of 11 have a separate proof in the paper, including 41 computer-checked unsatisfiability certificates for parameters 2 through 5. See [the scope table](../papers/11-double-stars/) before citing the threshold result. Neither audit can certify historical priority or verify a natural-language description by itself.

## Drafts 12–14

Run the following commands from this directory with the pinned toolchain.

~~~sh
lake exe cache get
bash check-frontiers.sh
~~~

The script scans the Frontiers and Stars sources for proof holes and undeclared shortcuts, builds [Frontiers](Frontiers.lean) and compares the output of [FrontierAudit.lean](FrontierAudit.lean) with the [saved transcript](frontiers-audit.txt). It prints the dependencies of 143 selected results. Its final pass checks the transitive axiom dependencies of all 843 theorem declarations across 75 Frontiers modules, including automatically generated helpers. Only propositional extensionality, classical choice and quotient soundness are allowed. Counts of declarations measure the scope of this check. They do not measure mathematical completeness.

| Paper | Entry points | Status |
| --- | --- | --- |
| [12](../papers/12-pauling/) | [Pauling](Frontiers/Pauling.lean), [Gauge](Frontiers/Gauge.lean), [Tournament](Frontiers/Tournament.lean) | `Ice.pauling`, `Ice.pauling_limit` and `Ice.theorem_two` prove both theorems from their graph hypotheses. `Ice.comparison` assumes `Ice.TournamentInput` for Section 7. |
| [13](../papers/13-four-star/) | [Star](Frontiers/Star.lean), [Equality](Frontiers/Equality.lean), [Block](Frontiers/Block.lean) | `Four.main` proves all four assertions of Theorem 1. The only input is a finite simple graph. |
| [14](../papers/14-star-asymptotics/) | [Hypercube](Frontiers/Hypercube.lean), [FixedPalette](Frontiers/FixedPalette.lean), [ManyLower](Frontiers/ManyLower.lean) | `Palette.fixed_palette` and `Palette.binary_palette` prove Theorem 1 with relative error. `Cube.many_lower` proves the lower side of Theorem 2. The upper side is partial. |

[Star](Frontiers/Star.lean) also proves `Palette.forbidden_iff` for every finite palette and every cap. [Torus](Frontiers/Torus.lean), [Profiles](Frontiers/Profiles.lean) and [Kernel](Frontiers/Kernel.lean) supply the common Fourier argument for 12 and 14. Each paper directory gives its proof map and remaining hypotheses.
