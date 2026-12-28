# Modular perfect matching counts

Checked on 28 December 2026. The question studied here is whether independent random edges give an asymptotically uniform perfect matching count modulo a fixed integer. The theorem is uniform over all factorizations of the order into edge size and matching size, both at least two, with an odd modulus required for graphs. It includes parity for every edge size at least three.

## Scope of the question

* [Esperet, Conjecture 4 and the paragraph following it](https://arxiv.org/pdf/2205.14904v2) asks about residues for **random regular bipartite** graphs or multigraphs, with odd degree equal to the modulus. He proposes positive lower bounds and discusses a possible uniform limit. See also [GAPCOMB, Problem 24](https://requile.github.io/open_problems_booklet.pdf#page=21). The independent model here leaves that conjecture open. Degree constraints destroy the independence used at every exposure.
* [Kolaitis and Kopparty, Theorem 2.4](https://arxiv.org/pdf/0904.2436) controls the distribution of bounded-size subgraph frequencies. [DeMarco, Kahn and Redlich, Theorems 1 and 2](https://arxiv.org/pdf/1402.2264v2) give the connected-graph formulation and the extension to sparse graphs. A perfect matching uses every vertex and has a growing number of components when the edge size is fixed.
* [Gao](https://arxiv.org/pdf/1105.5913v1) studies distributions of spanning subgraph counts and describes earlier results of Janson on perfect matchings. Real-valued limit laws after normalization leave individual congruence classes unresolved. [Gvozdić](https://arxiv.org/pdf/2608.19345) studies lower bounds under degree conditions, and [Frieze and Pérez-Giménez](https://arxiv.org/pdf/2611.16160v1) study contiguity for unions of random perfect matchings. Their models or conclusions differ from the independent residue question.
* For graphs the count is a hafnian. [Rudelson, Samorodnitsky and Zeitouni](https://arxiv.org/pdf/1409.3905) study a Gaussian estimator. [Facchi, Mariano, Parisi, Pascazio and Scardicchio](https://arxiv.org/pdf/2610.27872) study moments. For the characteristic-two background on graph adjacency matrices see [Fulman and Goldstein, Section 5.1](https://doi.org/10.1214/13-AOP889). The present theorem makes no assertion for graphs at even moduli.

## Proof ancestry

[Hunter, Kwan and Sauermann](https://arxiv.org/pdf/2603.15856v1) use incremental exposure and mixing for permanents over finite fields. [Sun, Yang and Zeng](https://arxiv.org/pdf/2608.06391v2) use collisions of coordinate classes and pair identification for uniform inputs. [Khodabandeh and Shinkar](https://arxiv.org/pdf/2612.20484v1) obtain exponential convergence for uniform inputs. A matrix permanent counts weighted perfect matchings between two prescribed parts.

[Manuscript 46](../46-permanent-universality/) in this collection supplies the orthogonality estimate, translation argument and subgroup method for independent nonuniform entries. The proof here reuses that work, including Lean code for finite probability, smoothing, packing and approximate periods. It develops the matching expansion, the difference operation on vertices, the uniform recurrence over edge sizes and the argument with complementary sets for vertex deletions. A coordinate missing one of the common vertices yields a strict probability bound even at even moduli for hyperedges of size at least three.

## Search limits

The search covered web and academic results, alphaXiv, eight DataCite queries with 124 distinct records and title screening of 186 URLs from aiXiv, Palomar and AIRR. Counts include unrelated matches. Terms included random hafnians, finite fields, modular subgraph counts, perfect matchings modulo a prime, parity, random hypergraphs and equidistribution. We followed the reference to Esperet back to the revised statement and checked the quantifiers in the subgraph frequency results.

We found no earlier proof of the stated uniform theorem and no attribution of this exact formulation as a named conjecture. This is a proposed new result in a related line of research. Search coverage and indexing delays limit any priority assessment.
