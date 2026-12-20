# Open problems · research in progress

**Cycle 29, 20 December 2026.** The three conjectures below remain unresolved here. These research checkpoints are separate from the [13 manuscripts](../PAPERS.md). The [handoff](HANDOFF.md) records the assumptions, gaps, and next arguments to test.

| Problem | Latest Lean result | Reproduction |
| --- | --- | --- |
| Frankl’s union-closed sets conjecture | A least weighted failure with a frequency cap forces a large connected component containing a Boolean cube. At equality in the three-sevenths bound, every deletion yields at least four paired traces of top weight. | [Guide](frankl/README.md) · [JointFace](frankl/JointFace.lean) · [TopPairs](frankl/TopPairs.lean) · [Audit](frankl/audit.txt) |
| Caccetta–Häggkvist, directed triangles | Lean proves the weighted inequality through eleven vertices. At any order, a fractional cover of cost at most two forces a strict level-weight bound in a minimum obstruction. | [Guide](order-eleven/README.md) · [Bound](order-eleven/formal/Twelve.lean) · [Audit](order-eleven/formal/audit.txt) · [Structural lemmas](order-eleven/structural/notes.md) |
| Bermond–Thomassen, disjoint cycles | A lower bound on missing pairs after deleting a triangle transversal yields a bound on every maximal packing of disjoint directed triangles in an orientation. | [Guide](bermond-thomassen/README.md) · [Packing](bermond-thomassen/Packing.lean) · [Audit](bermond-thomassen/audit.txt) |

The [order-eleven proof](order-eleven/formal/) reconstructs the graph constraints and propositional deductions as Lean theorems. The unrestricted problem remains open at larger orders. The [literature checks](sources/NOTES.md) include a Lean counterexample to an auxiliary covering lemma in a proposed proof of Frankl’s conjecture. The example satisfies Frankl’s conclusion.

## Reproduction

The research code uses Lean 4.34.1 and pinned dependencies in two projects, separate from the repository’s root build. The order-eleven and packing extensions share the directed-triangles project. Follow the linked guides from their respective directories. Each guide identifies the scope of the checked results.

## Historical archive

The [archive](archive/) includes the first 26 research cycles, 32 checkpoint ZIPs, experiments, earlier approaches and 133 SAT instances and proof traces. It preserves the original files, including references to working copies that were private at the time. These materials are now public. No key is needed. Exploratory tests, failed approaches and literature notes are distinguished from verified results in the cycle log and project guides.

To restore the historical files on Linux, install Bash, GNU coreutils, GNU tar and zstd. From the repository root run

```sh
bash research/restore.sh "$HOME/solvedmath-research"
```

Choose a new directory outside the checkout. Allow 1 GB of free space for the restore. The script checks both the archive and its extracted contents. In the restored directory, start with HANDOFF.md and research-loop/STATUS.md. The live projects can be read and built directly from this checkout.
