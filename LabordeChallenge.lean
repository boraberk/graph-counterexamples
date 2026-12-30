/-
Copyright 2026 The Formal Conjectures Authors and Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Stable sets meeting every longest path of a digraph

Laborde, Payan and Xuong conjectured in 1982 that every finite digraph has a stable set which
meets every longest directed path [LPX83]. This is the case $q = 1$ of the Directed Path Partition
Conjecture [FADDO05]. Ai, Wang and Zhao disproved both, even for oriented graphs [AWZ26].

*References:*
* [LPX83] Laborde, J. M., Payan, C., Xuong, N. H. (1983). "Independent sets and longest directed
  paths in digraphs." In *Graphs and other combinatorial topics (Prague, 1982)*, Teubner-Texte
  Math. 59, pp. 173--177.
* [FADDO05] Frick, M., van Aardt, S., Dlamini, G., Dunbar, J., Oellermann, O. (2005). "The directed
  path partition conjecture." *Discuss. Math. Graph Theory* 25, pp. 331--343.
* [AWZ26] Ai, J., Wang, X., Zhao, R. (2026). "Counterexamples to the Laborde–Payan–Xuong Conjecture
  and the Directed Path Partition Conjecture."
  [arXiv:2611.36316](https://arxiv.org/abs/2611.36316)
-/

@[expose] public section

namespace LabordePayanXuong

variable {V : Type*}

/-- A directed path of `D`, given by the list of its vertices: a non-empty sequence of distinct
vertices with an arc from each vertex to the next. -/
def IsDipath (D : Digraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj

/-- The largest number of vertices on a directed path of `D` all of whose vertices lie in `A`,
that is, $\lambda(D[A])$; it is `0` if `A` is empty. -/
noncomputable def pathOrder (D : Digraph V) (A : Set V) : ℕ :=
  sSup {n | ∃ p, IsDipath D p ∧ (∀ v ∈ p, v ∈ A) ∧ p.length = n}

/-- A longest directed path of `D`. -/
def IsLongestDipath (D : Digraph V) (p : List V) : Prop :=
  IsDipath D p ∧ ∀ q, IsDipath D q → q.length ≤ p.length

/-- The set `A` has a vertex on every longest directed path of `D`. -/
def MeetsLongestDipaths (D : Digraph V) (A : Set V) : Prop :=
  ∀ p, IsLongestDipath D p → ∃ v ∈ p, v ∈ A

/-- A stable set of `D`: no arc joins two distinct vertices of it. Loops, which `Digraph` allows,
play no role here or in directed paths. -/
def IsStable (D : Digraph V) (S : Set V) : Prop :=
  S.Pairwise fun u v ↦ ¬ D.Adj u v

/--
For every $\ell \ge 28$ there is an oriented graph with $\ell(\ell + 3)$ vertices whose longest
directed paths have $\ell$ vertices and in which no stable set meets every longest directed path
[AWZ26, Theorem 1.3].
-/
theorem laborde_payan_xuong_conjecture.variants.oriented (l : ℕ) (hl : 28 ≤ l) :
    ∃ D : Digraph (Fin (l * (l + 3))), (∀ u v, D.Adj u v → ¬ D.Adj v u) ∧
      pathOrder D Set.univ = l ∧ ¬ ∃ S, IsStable D S ∧ MeetsLongestDipaths D S := by
  sorry

/--
**The Laborde–Payan–Xuong conjecture** [LPX83], refuted in [AWZ26]: every finite digraph has a
stable set which meets every longest directed path.
-/
theorem laborde_payan_xuong_conjecture :
    ¬ ∀ {V : Type} [Finite V] (D : Digraph V),
      ∃ S : Set V, IsStable D S ∧ MeetsLongestDipaths D S := by
  sorry

/--
**The Directed Path Partition Conjecture** [FADDO05], refuted in [AWZ26]: if the longest directed
paths of a finite digraph $D$ have $\lambda(D)$ vertices and $1 \le q \le \lambda(D) - 1$, then the
vertex set has a partition $(A, B)$ with $\lambda(D[A]) \le q$ and $\lambda(D[B]) \le \lambda(D) - q$.

The case $q = 1$ is the Laborde–Payan–Xuong conjecture. The proof uses only
$q = 1$; that every $q \ge 1$ fails [AWZ26, Theorem 1.5] is not part of this
formalization. The Path Partition Conjecture for undirected graphs is not affected.
-/
theorem directed_path_partition_conjecture :
    ¬ ∀ {V : Type} [Finite V] (D : Digraph V) (q : ℕ), 1 ≤ q → q < pathOrder D Set.univ →
      ∃ A : Set V, pathOrder D A ≤ q ∧ pathOrder D Aᶜ ≤ pathOrder D Set.univ - q := by
  sorry

end LabordePayanXuong
