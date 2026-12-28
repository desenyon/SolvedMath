# Base orderability and the common covering problem of Davies and McDiarmid

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive](source.zip) · [Statement](lean/Fidelity.lean) · [Proof map](proof-map.tsv)

Two base orderable matroids on twelve elements each have covering number two. Their common covering number is three. This answers the question attributed to Davies and McDiarmid in [Bérczi and Schwarcz, page 3, immediately before Remark 2](https://arxiv.org/pdf/2302.01445v1#page=3). The original theorem for strongly base orderable matroids is unaffected.

The paper includes the whole example as one hexadecimal integer and a short exhaustive check. A SAT search helped find the first family of bases. The proof requires neither the search nor any assumption about its correctness.

## Proof guide

| Step | Lean source |
| --- | --- |
| The integer defining the example and auxiliary masks | [Truth](lean/N/Truth.lean) |
| Check a batch of matching certificates | [Scan](lean/N/Scan.lean) |
| Interpret bit operations as set exchanges and disjoint unions | [Bits](lean/N/Bits.lean) |
| Produce a bijection on the differences with both swaps valid | [Match](lean/N/Match.lean) |
| Check witnesses by kernel reduction and account for every basis | [32 batches](lean/N/Cert/), [Catalogue](lean/N/Catalogue.lean) |
| The partition into pairs and the obstruction to complementary transversals | [Pair](lean/N/Pair.lean) |
| Construct both Mathlib matroids and prove tightness of a two-set cover | [Bases](lean/N/Bases.lean) |
| The three covering numbers | [Rainbow](lean/Rainbow.lean) |

## Statement audit

[Independent.counterexample](lean/Fidelity.lean) uses Mathlib matroids with the entire twelve-element ground set. It specifies both basis predicates, both ranks, and a bijection for every pair of bases, including overlapping bases. Both exchanged sets must be bases. Extending the bijection by the identity on the intersection gives the convention using the whole bases.

The cover predicates use arbitrary families indexed by a finite type of size $k$. Their union must be the entire ground set. Repetitions and overlaps are allowed. Each value is proved to be the minimum. In the common case the same sets must be independent in both matroids.

The table is a definition. In contrast, every auxiliary mask and proposed exchange is subject to proof. A row of the matching matrix is indexed by a point of the later basis. Each bit denotes an earlier basis. The row and column checks prove existence and uniqueness of the matching partners at each bit. Each nonempty entry requires a successful swap in the later basis and verifies the opposite swap simultaneously for every earlier basis named by its bits. All computations use kernel reduction. The local options adjust recursion and computation limits.

## Verification

In a new checkout on Linux with Elan, Git, Bash, Python 3, GNU core utilities and bubblewrap with user namespaces, run

    cd lean
    lake exe cache get
    bash verify.sh
    bash single.sh
    bash external.sh
    bash fresh.sh

The project pins Lean 4.35.0 and Mathlib. The [axiom report](lean/audit.txt) and [single-root export](lean/single.txt) cover all 72 named results. Leanchecker [replayed all 41 modules](lean/local-replay.txt). Nanoda accepted the [full export](lean/external.txt) and the [fresh project export](lean/fresh.txt) with 4,511 theorems each, including dependencies. Both exports agree byte for byte. The only axioms are propositional extensionality, classical choice and quotient soundness.

Run pdflatex on main.tex three times to typeset the unsigned draft. It awaits human review.
