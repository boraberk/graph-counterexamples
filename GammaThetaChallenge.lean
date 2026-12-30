/-
Copyright 2026 The Formal Conjectures Authors and Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

/-!
# The Gamma-Theta conjecture on eternal domination is false

Guards occupy a set $D$ of vertices of a finite graph $G$. An attacker repeatedly picks a vertex
$v \notin D$, and the defender must move one guard along an edge from a neighbour $u \in D$ of $v$
to $v$. The eternal domination number $\gamma_\infty(G)$ is the least number of guards that can
answer every infinite sequence of attacks. Always
$\gamma(G) \le \gamma_\infty(G) \le \theta(G)$, where $\gamma(G)$ is the domination number and
$\theta(G)$ is the clique cover number. The Gamma-Theta conjecture said that
$\gamma(G) = \gamma_\infty(G)$ implies $\gamma_\infty(G) = \theta(G)$.

*Reference:* [AK26] T. Adamczewski and W. F. Klostermeyer, *A Counterexample to an Eternal
Domination Conjecture*, [arXiv:2609.11500](https://arxiv.org/abs/2609.11500).
-/

@[expose] public section

open SimpleGraph

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The domination number of a graph `G` is the minimum size of a dominating
set. It is `0` if there are no vertices. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

end SimpleGraph

namespace EternalDomination

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A family `F` of guard configurations is eternally secure if, from every configuration in `F`,
every attack on an unguarded vertex `v` can be answered by moving a guard from a neighbour `u` of
`v` to `v`, so that the new configuration is again in `F`. -/
def IsEternalFamily (G : SimpleGraph V) (F : Set (Finset V)) : Prop :=
  ∀ D ∈ F, ∀ v ∉ D, ∃ u ∈ D, G.Adj u v ∧ insert v (D.erase u) ∈ F

/-- The eternal domination number $\gamma_\infty(G)$: the least size of a guard configuration
that lies in an eternally secure family. -/
noncomputable def eternalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ F, IsEternalFamily G F ∧ ∃ D ∈ F, D.card = k}

/--
**The Gamma-Theta conjecture is false.** The conjecture said: if the domination number $\gamma(G)$
of a finite graph $G$ equals its eternal domination number $\gamma_\infty(G)$, then
$\gamma_\infty(G)$ equals the clique cover number $\theta(G)$. Here $\theta(G)$ is written as the
chromatic number of the complement of $G$.

The counterexample, due to Adamczewski and Klostermeyer [AK26], is the complement $G$ of the
Berlekamp–van Lint–Seidel graph, the strongly regular graph with parameters $(243, 22, 1, 2)$. The
proof in the Solution shows $\gamma(G) = \gamma_\infty(G) = 3$ and $\theta(G) > 3$.
-/
theorem gamma_theta_conjecture :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.dominationNumber = eternalDominationNumber G →
        (eternalDominationNumber G : ℕ∞) = Gᶜ.chromaticNumber := by
  sorry

end EternalDomination
