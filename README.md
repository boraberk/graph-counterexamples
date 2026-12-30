# Counterexamples to two conjectures in graph theory

Lean 4.36.0 proofs that the Gamma-Theta conjecture on eternal domination, the Laborde–Payan–Xuong conjecture and the Directed
Path Partition Conjecture are false. The counterexamples are not ours: they come from two 2026 preprints, cited below.

The repository has two parts, each with its own Challenge, Solution and Comparator configuration.

| part | Challenge | proof | configuration | metadata |
|---|---|---|---|---|
| Gamma-Theta | `GammaThetaChallenge.lean` | `GraphCounterexamples/GammaTheta.lean` | `comparator-gamma-theta.json` | `metadata/gamma-theta/formalization.yaml` |
| Laborde–Payan–Xuong | `LabordeChallenge.lean` | `GraphCounterexamples/Laborde.lean` | `comparator-laborde-payan-xuong.json` | `metadata/laborde-payan-xuong/formalization.yaml` |

The statements and the definitions are those of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), pull requests 12906 and 12911.

## The Gamma-Theta conjecture

Guards stand on a set D of vertices of a finite graph G. When a vertex v outside D is attacked, one guard must move along an edge
to v. The eternal domination number is the least number of guards that can answer every infinite sequence of attacks. It lies
between the domination number and the clique cover number. The conjecture said that if it equals the domination number, then it
also equals the clique cover number.

`EternalDomination.gamma_theta_conjecture` states that this is false. The counterexample is due to T. Adamczewski and
W. F. Klostermeyer, [arXiv:2609.11500](https://arxiv.org/abs/2609.11500): the complement of the Berlekamp–van Lint–Seidel graph H,
the strongly regular graph with parameters (243, 22, 1, 2).

The proof in Lean:

1. H is the Cayley graph on F₃⁵ whose connection set S consists of the 11 columns of a parity check matrix of the ternary Golay
   code and their negatives. The kernel checks (`decide`) that every y has 22, 1 or 2 representations as a sum of two elements of
   S, according to whether y = 0, y ∈ S, or neither.
2. A set dominates the complement of H exactly when its vertices have no common neighbour in H. Any two vertices have one, so the
   domination number is at least 3, and a triangle of H gives equality.
3. Suppose a, b, c have no common neighbour in H and v is attacked. If no guard could answer, then v and suitable common neighbours
   would form, with a, b, c, seven vertices of a cube v + Σ εᵢsᵢ, and its last vertex would be a common neighbour of a, b, c.
   The cases where v is adjacent in H to some of a, b, c contradict the fact that an edge of H lies in one triangle. So three
   guards suffice. The paper finds this value by a computer check over all dominating sets of size 3.
4. The clique cover number of the complement of H is the chromatic number of H. In a 3-colouring of H, every colour class meets
   every triangle x, x + s, x − s once. Counting the walks of length two that end in a colour class in two ways gives a
   contradiction. So the clique cover number is larger than 3. The paper's bound of 6 is not formalized.

## The Laborde–Payan–Xuong conjecture

The conjecture (1982) said that every finite digraph has a stable set which meets every longest directed path. It is the case
q = 1 of the Directed Path Partition Conjecture. The counterexamples are due to J. Ai, X. Wang and R. Zhao,
[arXiv:2611.36316](https://arxiv.org/abs/2611.36316).

- `LabordePayanXuong.laborde_payan_xuong_conjecture.variants.oriented`: for every l ≥ 28 there is an oriented graph with l(l + 3)
  vertices whose longest directed paths have l vertices and in which no stable set meets all of them (Theorem 1.3 of the paper).
- `LabordePayanXuong.laborde_payan_xuong_conjecture`: the conjecture is false.
- `LabordePayanXuong.directed_path_partition_conjecture`: the Directed Path Partition Conjecture is false, because its case q = 1
  is the first conjecture. Theorem 1.5 of the paper, that it fails for every q, is not formalized.

The digraph has a directed path of l vertices, the spine, and one block for each spine vertex. A block has a gadget on 14 vertices,
which contains a directed triangle, and a directed path cut into two parts. The proof shows that no directed path has more
than l vertices. It then takes a stable set that meets the spine in a vertex z. In the block of z the set has at most one vertex,
which lies on the triangle, and the block has a longest path that avoids it. The paths inside the gadget are bounded by a search that the
kernel checks with `decide`; the rest is a proof for all l.

`Digraph` allows loops. They play no role in directed paths or in stable sets as defined here.

## Scope

All proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. We do not claim that the counterexamples are smallest.
Both papers are preprints and, as far as we know, not refereed.

## Earlier formalizations

Neither result is new in Lean, and we found neither in the Palomar registry.

- Google DeepMind's [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2609.11500) (December
  2026) formalizes the whole paper on the Gamma-Theta conjecture, including the bound 6, and also proves the defence step without
  enumeration. We found it after our proof was written.
- An [entry of open-math-agents](https://github.com/lefttosolve2/open-math-agents/pull/209344) has a Lean proof for the smallest
  Laborde–Payan–Xuong counterexample, with 868 vertices.

We have built neither of them, and nothing from them is used here. The present proofs are for the statements in Formal Conjectures.

## How this was made

Claude (Anthropic, in Claude Code) wrote the Lean statements and proofs, and the definitions that Formal Conjectures did not already have, from the
papers, under the direction of the author, Bora Berk Akdeniz. Both counterexamples were first recomputed with Python scripts. An automated reviewer of Formal Conjectures found the
statements faithful to the sources. The proofs have been checked by Lean, not by an independent human reader.

## Build

```
lake exe cache get
lake build
```

## Licence

Apache-2.0. The definitions and the statements are copied from Formal Conjectures (Copyright The Formal Conjectures Authors,
Apache-2.0).
