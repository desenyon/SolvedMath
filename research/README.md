# Open problems · research in progress

**Paused on 17 December 2026.** Both conjectures remain open in this work. The Lean projects prove partial results and reductions. Neither project is counted in the [paper indexes](../PAPERS.md).

[Read the handoff](HANDOFF.md) for the exact hypotheses, remaining gaps and next steps.

| Project | Latest result | Starting point |
| --- | --- | --- |
| Frankl’s union-closed sets conjecture | A chain of repeated rows is necessary in a least weighted failure. Conditional frequency bounds follow from internal edges of the Boolean cube. | [Proof guide](frankl/README.md) · [Sparse.lean](frankl/Sparse.lean) · [Audit](frankl/audit.txt) |
| Caccetta–Häggkvist, directed triangles | In the weighted extremal reduction, a vertex with only one successor forces at least fourteen vertices. | [Proof guide](directed-triangles/README.md) · [SixSide.lean](directed-triangles/side/SixSide.lean) · [Audit](directed-triangles/side/proof-audit.txt) |

## Reproduction

Each project has its own Lean 4.34.1 toolchain file, pinned mathlib, build scripts, audit and checksums. Run the instructions in the corresponding proof guide from inside that directory. The research projects are separate from the root Lean build.

The [archive](archive/) includes all 26 research cycles, 32 checkpoint ZIPs, experiments, earlier approaches and 133 SAT instances and proof traces. It preserves the original files, including references to working copies that were private at the time. These materials are now public. No key is needed. Exploratory tests, failed approaches and literature notes are distinguished from verified results in the cycle log and project guides.

To restore the historical files on Linux, install Bash, GNU coreutils, GNU tar and zstd. From the repository root run

```sh
bash research/restore.sh "$HOME/solvedmath-research"
```

Choose a new directory outside the checkout. Allow 1 GB of free space for the restore. The script checks both the archive and its extracted contents. In the restored directory, start with HANDOFF.md and research-loop/STATUS.md. To read or build the two current projects, no archive extraction is necessary.
