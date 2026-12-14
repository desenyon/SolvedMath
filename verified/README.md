# Lean proofs for the graph theory drafts

This directory is a separate Lake project. Lean 4.19.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json) are pinned. From the repository root, with elan installed, run

```sh
cd verified
lake exe cache get
bash check.sh
```

The script scans the sources for proof holes and declared axioms, builds both libraries and replays both audits. The comparisons against the saved transcripts check the printed definitions, theorem statements and axiom dependencies. For a fresh project build, start in a clean checkout. Mathlib's compiled cache can be reused.

| Draft | Imports | Audit command from this directory | Reference output |
| --- | --- | --- | --- |
| [10, edge colorings](../papers/10-stars/) | [Stars.lean](Stars.lean) | `lake env lean Audit.lean` | [audit.txt](audit.txt) |
| [11, double stars](../papers/11-double-stars/) | [Ramsey.lean](Ramsey.lean) | `lake env lean RamseyAudit.lean` | [ramsey-audit.txt](ramsey-audit.txt) |

All audited results depend only on propositional extensionality, classical choice and quotient soundness. Small fixed colorings use kernel reduction. None of these proofs depends on an external enumeration or SAT result.

For paper 10 the 31 audited declarations cover the star condition, the sharp bound and growth constant, quantitative stability, the equality characterization, and the recurrence and structure of maximizers for n + 6 ≥ 500. The [proof guide](../papers/10-stars/) maps the argument to individual modules. The recurrence gives a sufficient threshold. The final pass of `Audit.lean` also checks the dependencies of all 298 theorem declarations across the 29 Stars proof modules, including generated helpers. For 11 it includes the large balanced cases, explicit infinite families, the scaling theorem, existence of the limit and its bounds. The small positive cases of 11 have a separate proof in the paper, including 41 computer-checked unsatisfiability certificates for parameters 2 through 5. See [the scope table](../papers/11-double-stars/) before citing the threshold result. Neither audit can certify historical priority or verify a natural-language description by itself.
