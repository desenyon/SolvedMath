# Binary matroids whose circuits cannot be covered by a path

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

[Bérczi and Schwarcz, Conjecture 2](https://arxiv.org/pdf/2302.01445v1#page=12) asks for an alternating path that covers every circuit in the union of two bases. The binary counterexamples here have disjoint bases whose union is the full ground set. Every order of the elements misses a circuit, even if the last and first elements count as adjacent.

The [research group problem page](https://berkri.web.elte.hu/memmorg/index.php/open-problems/covering-the-circuits-of-block-matroids-by-paths/) calls this Conjecture 1. The second conjecture on that page asks only about fundamental circuits. The argument here concerns the full circuit family.

## Proof guide

| Step | Lean source |
| --- | --- |
| Construct the vector matroid from two ordered binary bases and count the choices | [Base](lean/N/Base.lean) |
| Encode each block by a nonzero word and retain all unused coordinates | [Pack](lean/N/Pack.lean) |
| Deduce nonzero differences from independence, recover the representation and bound the number of records | [Test](lean/N/Test.lean) |
| Compare the two counts in natural numbers | [Bound](lean/N/Bound.lean) |
| Place the tested sets at nonconsecutive positions, including across the end of the order | [Cycle](lean/N/Cycle.lean) |
| Extract a missed circuit for each ordering | [CircuitPaths](lean/CircuitPaths.lean) |

## Statement audit

[Independent.circuit_paths](lean/Fidelity.lean) quantifies over every rank of the form $2^{r+14}$ for a nonnegative integer $r$. The two summands of the ground set are disjoint bases. Independence agrees on all subsets with linear independence over the field of two elements. Positions come from an arbitrary bijection. The circuit may depend on that bijection. Quantifying over ordered pairs of its elements rules out both orientations of every consecutive pair and also the edge joining the last and first positions.

The proof is by counting. It does not extract a particular binary matrix. The conclusion concerns a single path or cycle. It leaves open what happens for general disjoint unions of cycles.

## Verification

In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The project pins Lean 4.35.0 and Mathlib. The [axiom report](lean/audit.txt) and [single-root export](lean/single.txt) cover all 30 named results. Leanchecker [replayed all seven modules](lean/local-replay.txt). Nanoda accepted the [full export](lean/external.txt) and the [fresh project export](lean/fresh.txt) with 12,179 theorems each, including dependencies. Both exports agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex on main.tex three times to typeset the unsigned draft. It awaits human review.
