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

In the same directory, after obtaining the Mathlib cache, run `bash check-frontiers.sh`. This builds [Frontiers](Frontiers.lean), replays [FrontierAudit.lean](FrontierAudit.lean) and compares the result with the [saved output](frontiers-audit.txt). The eight modules contain 85 theorem declarations including generated helpers. The audit checks every theorem dependency against the same three permitted axioms and prints the axiom sets for 25 selected results.

| Paper | Source | Scope |
| --- | --- | --- |
| [12](../papers/12-pauling/) | [Entropy](Frontiers/Entropy.lean), [Pin](Frontiers/Pin.lean), [Signed](Frontiers/Signed.lean), [Pivots](Frontiers/Pivots.lean) | The determinant bound applies when the row sums are bounded by the original degrees. The sharp loss calculation assumes the prefix bounds derived by elimination in the text. |
| [13](../papers/13-four-star/) | [Four](Frontiers/Four.lean), [Network](Frontiers/Network.lean), [Fifth](Frontiers/Fifth.lean) | Local finite calculations and general comparison tools. The incidence interpretation and equality proof are in the paper. |
| [14](../papers/14-star-asymptotics/) | [Palette](Frontiers/Palette.lean) | Algebraic estimates in the argument. The graph counting, probabilistic and asymptotic steps are in the paper. |

All three formalizations are partial. See the paper directories for the mathematical assumptions and remaining steps.
