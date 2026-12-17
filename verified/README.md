# Graph theory in Lean

This directory is a separate Lake project. Lean 4.19.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json) are pinned. From the repository root, with elan installed, run

```sh
cd verified
lake exe cache get
bash check.sh
bash check-frontiers.sh
bash check-calculations.sh
```

`check.sh` scans the sources for proof holes and declared axioms, builds Stars and Ramsey and replays their audits. The comparisons against the saved transcripts check the printed definitions, theorem statements and axiom dependencies. For a fresh project build, start in a clean checkout. Mathlib's compiled cache can be reused.

| Manuscript | Imports | Audit command from this directory | Reference output |
| --- | --- | --- | --- |
| [10, edge colorings](../papers/10-stars/) | [Stars.lean](Stars.lean) | `lake env lean Audit.lean` | [audit.txt](audit.txt) |
| [11, double stars](../papers/11-double-stars/) | [Ramsey.lean](Ramsey.lean) | `lake env lean RamseyAudit.lean` | [ramsey-audit.txt](ramsey-audit.txt) |

All audited results depend only on propositional extensionality, classical choice and quotient soundness. Small fixed colorings use kernel reduction. None of these proofs depends on an external enumeration or SAT result.

For paper 10 the 31 audited declarations cover the star condition, the sharp bound and growth constant, quantitative stability, the equality characterization, and the recurrence and structure of maximizers for n + 6 ≥ 500. The [proof guide](../papers/10-stars/) maps the argument to individual modules. The recurrence gives a sufficient threshold. The final pass of `Audit.lean` also checks the dependencies of all 298 theorem declarations across the 29 Stars proof modules, including generated helpers. For 11 it includes the large balanced cases, explicit infinite families, the scaling theorem, existence of the limit and its bounds. The small positive cases of 11 have a separate proof in the paper, including 41 computer-checked unsatisfiability certificates for parameters 2 through 5. See [the scope table](../papers/11-double-stars/) before citing the threshold result. Neither audit can certify historical priority or verify a natural-language description by itself.

## Frontiers

`check-frontiers.sh` scans for proof holes and declared axioms, builds [Frontiers](Frontiers.lean) and compares [FrontierAudit.lean](FrontierAudit.lean) with the [saved output](frontiers-audit.txt). The audit prints axiom reports for 144 selected declarations and checks the transitive dependencies of all 840 theorem declarations across 75 modules, including generated helpers. These counts measure audit scope.

| Topic | Entry points | What Lean proves |
| --- | --- | --- |
| [13 · Four-edge stars](../papers/13-four-star/) | [Star](Frontiers/Star.lean), [Equality](Frontiers/Equality.lean), [Block](Frontiers/Block.lean) | `Four.main` proves all four assertions of Theorem 1 from the graph definitions. `Four.decimal` encloses the growth constant between consecutive multiples of $10^{-8}$. |
| Eulerian orientations | [Pauling](Frontiers/Pauling.lean), [Gauge](Frontiers/Gauge.lean), [CompleteGraph](Frontiers/CompleteGraph.lean) | `Ice.pauling` and `Ice.pauling_limit` give finite entropy bounds and convergence. `Ice.theorem_two` gives a signed integral formula. |
| Star colorings | [FixedPalette](Frontiers/FixedPalette.lean), [Hypercube](Frontiers/Hypercube.lean), [ManyLower](Frontiers/ManyLower.lean) | `Palette.fixed_palette` and `Palette.binary_palette` give two-sided estimates for fixed palettes. `Cube.many_lower` gives a lower bound for growing palettes. |

[Star](Frontiers/Star.lean) also proves `Palette.forbidden_iff` for every finite palette and cap. [Torus](Frontiers/Torus.lean), [Profiles](Frontiers/Profiles.lean) and [Kernel](Frontiers/Kernel.lean) supply the common Fourier argument.

## Independent calculations

Run `bash check-calculations.sh` with Python 3.10 or newer and NumPy. It compares the [orientation](checks/orientations.py) and [palette](checks/palettes.py) tests, the sanity checks for 11 and the calculations for 13 with their saved outputs. Floating-point tests are diagnostic. The larger [graph enumeration](../papers/10-stars/checks/run.sh) and [SAT replay](../papers/11-double-stars/checks/replay.py) have separate prerequisites described in the paper directories.

Each graph source archive includes the manuscript source, the complete shared Lean project and the inputs for the three scripts above. The PDF is available separately. From the repository root, run `python3 scripts/graph_archives.py --check` to compare every archived file with the checkout. Omit `--check` to rebuild the archives.
