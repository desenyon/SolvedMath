# How many distinct permanents do sign matrices have?

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Literature review](LITERATURE.md) · [Main statements](lean/Range.lean)

Unsigned manuscript for independent review. Let R(n) be the number of integers attained by the permanent of an n by n sign matrix. The theorem gives n^n ≤ R(n)^256 for every n ≥ 4096 and determines the order of log R(n) as n log n. The proof constructs ordered pairs of sign matrices whose permanent differences distinguish all the input words. The argument counts values without a probability model.

## Proof guide

| Argument | Lean source |
| --- | --- |
| Commuting variables of square zero and extraction of the permanent | [Algebra](lean/Range/Algebra.lean), [Columns](lean/Range/Columns.lean) |
| Paired columns, parity cancellation and prescribed integer weights | [Parity](lean/Range/Parity.lean), [Block](lean/Range/Block.lean), [Signal](lean/Range/Signal.lean) |
| Path recurrence, factorial estimates and separation of successive weights | [Weights](lean/Range/Weights.lean), [Ratio](lean/Range/Ratio.lean) |
| Path products, filling the remaining rows and deletion of one column | [Chain](lean/Range/Chain.lean), [Passive](lean/Range/Passive.lean), [Path](lean/Range/Path.lean) |
| Only the linear term varies, and every column has signs | [Output](lean/Range/Output.lean), [Values](lean/Range/Values.lean) |
| Signed digits, separation of words and paired positions | [Digits](lean/Range/Digits.lean), [Encode](lean/Range/Encode.lean) |
| Injection into ordered pairs, dimensions, finite bounds and asymptotic order | [Count](lean/Range/Count.lean), [Range](lean/Range.lean) |

SignRange.values_iff identifies the finite set with all attainable integers for the usual Mathlib permanent. SignRange.response allows a fixed additive term common to all inputs. SignRange.count proves the injection bound and SignRange.order gives the asymptotic statement.

## Verification

From the manuscript directory with elan and Lean 4.35.0 installed, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash external.sh

The first script scans for proof shortcuts, builds the project, audits the statements and replays all 16 modules. The second exports all 74 named results and their dependencies for paranoid checking. On Linux systems where bubblewrap cannot mount /run/user, use the included wrapper to supply a temporary filesystem there.

    COMPARATOR_BWRAP="$PWD/bwrap-run" bash external.sh

The [audit](lean/audit.txt) reports no axioms beyond propositional extensionality, classical choice and quotient soundness. The [local replay](lean/local-replay.txt), [six external checks](lean/external.txt) and [checksum](lean/export-sha256.txt) record the verification. Two separate builds produced identical exports. The kernels count primitive declarations differently.

Run **python3 check.py** for [exact tests](checks.txt). These compare the formula with a subset expansion on the active rows and an independent count on the remaining rows. At orders 12 and 16 the script also evaluates both matrices directly for each input. The tests are separate from the proof. Run pdfLaTeX twice on main.tex to build the draft. The second disclosure sentence is disabled until independent human review has occurred.
