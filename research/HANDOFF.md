# Research handoff · 17 December 2026

The work is paused. Both original conjectures remain unresolved here. No new paper has been added.

## Frankl’s union-closed sets conjecture

The [original statement](frankl/Frankl/Base.lean) allows the empty set and requires a nonempty member. Each distinct set is one row. The weight of a row is a nonnegative real that increases weakly under inclusion. A weighted failure has every active element in rows of strictly less than half the total weight. A **least weighted failure** has the fewest active elements among weighted failures in the same ambient type. See [the equivalence with the original problem](frankl/weighted.md).

Deleting an element may cause two rows to coincide. [OneTrace](frankl/OneTrace.lean) characterizes when one distribution can work on both the projected and original tables if only one projected row occurs twice. [ThreeTwins](frankl/ThreeTwins.lean) shows that deleting a least-frequent element in a least weighted failure must produce a strict inclusion chain of three repeated rows. The one-row argument cannot by itself eliminate such a failure.

Let n be the number of active elements and N the number of nonempty rows. For a least weighted failure, [Sparse](frankl/Sparse.lean) proves that N⁷ ≤ 4ⁿ forces some element to carry strictly more than 3/7 of the weight. The stronger size restriction N⁹ ≤ 4ⁿ forces a frequency strictly above 4/9. These implications depend on both minimality and size. The half-frequency conclusion remains open.

### Next argument to check

Take a nonempty set D of coordinate directions. Let M consist of the positive-weight rows other than the empty and full rows. Label each row by the coordinates outside D. The endpoints of every edge in directions D have the same label.

1. [Cube.inside_need](frankl/Interior.lean) bounds the total lower-endpoint weight of these internal edges from below by |D|(W − 2a) plus the total weight of the rows missing just one element of D. Here W is total weight and a is a cap on all element frequencies. The missing-one rows are the full ground set with one element of D removed.
2. [Cube.classes_rate](frankl/EdgeClasses.lean) bounds 2d times that edge weight from above by k times the weight of M if every label class of size L satisfies Lᵈ ≤ 2ᵏ.
3. [Cube.middle_loss](frankl/Interior.lean) proves that M has strictly smaller weight than W.

The proposed next step is to combine these inequalities for k = 2|D| and d = 7 or 9. This combination has not been formalized. Large label classes remain an obstacle. A further possibility is to split the classes into connected components using edges only in D.

The latest [audit](frankl/audit.txt) covers 934 theorem declarations including helpers across 97 proof modules. Two builds gave identical audits. Both kernel replays passed. See the [reproduction instructions](frankl/README.md#reproduction).

## Directed triangles

The [target](directed-triangles/Triangle.lean) asks for a directed triangle in every nonempty finite oriented graph with minimum outdegree at least one third of its order. The reduction selects a triangle-free weighted obstruction of minimum order and then maximizes the number of arcs.

[SixSide](directed-triangles/side/SixSide.lean) shows that a unique successor in this extremal setting forces at least fourteen vertices. The general weighted result through order ten and the precise remaining case are in the [proof guide](directed-triangles/README.md). Resume with both minimum degrees at least two, beginning at order eleven. After restoring the archive, see research-loop/twentieth/next.md and research-loop/nineteenth/next.md for the outstanding inequalities and the limits of the searches.

## Sources and publication status

The last checked [OpenAI math revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676) includes [family 173](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/173.md) and [family 175](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/175.md). They motivated comparisons on minimal obstructions and weighted covering arguments. Recheck current literature and the original formulations before resuming. The historical notes include experimental ideas and reported claims that have not been independently verified.

Keep an unrestricted solution separate from the conditional results above. Before drafting a paper, compare the full theorem with its source, review the proof independently and complete the Lean proof without holes, added axioms or unchecked computation. Update both paper indexes only after the paper and its sources have been verified. The existing 13 papers retain their published coverage notes.
