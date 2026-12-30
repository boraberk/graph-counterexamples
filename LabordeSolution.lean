/-
Copyright 2026 The Formal Conjectures Authors and Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GraphCounterexamples.Laborde

/-! The proofs of the statements in `LabordeChallenge`. -/

@[expose] public section

namespace LabordePayanXuong

variable {V : Type*}

/--
For every $\ell \ge 28$ there is an oriented graph with $\ell(\ell + 3)$ vertices whose longest
directed paths have $\ell$ vertices and in which no stable set meets every longest directed path
[AWZ26, Theorem 1.3].
-/
theorem laborde_payan_xuong_conjecture.variants.oriented (l : ℕ) (hl : 28 ≤ l) :
    ∃ D : Digraph (Fin (l * (l + 3))), (∀ u v, D.Adj u v → ¬ D.Adj v u) ∧
      pathOrder D Set.univ = l ∧ ¬ ∃ S, IsStable D S ∧ MeetsLongestDipaths D S :=
  exists_counterexample l hl

/--
**The Laborde–Payan–Xuong conjecture** [LPX83], refuted in [AWZ26]: every finite digraph has a
stable set which meets every longest directed path.
-/
theorem laborde_payan_xuong_conjecture :
    ¬ ∀ {V : Type} [Finite V] (D : Digraph V),
      ∃ S : Set V, IsStable D S ∧ MeetsLongestDipaths D S := by
  intro h
  obtain ⟨D, -, -, hD⟩ := laborde_payan_xuong_conjecture.variants.oriented 28 le_rfl
  exact hD (h D)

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
  refine fun h ↦ laborde_payan_xuong_conjecture fun {V} _ D ↦ ?_
  by_cases h1 : 1 < pathOrder D Set.univ
  · obtain ⟨A, hA, hB⟩ := h D 1 le_rfl h1
    refine ⟨A, isStable_of_pathOrder_le_one hA, fun p hp ↦ ?_⟩
    by_contra! hc
    have := length_le_pathOrder (A := Aᶜ) hp.1 hc
    have := hp.length_eq
    omega
  · refine ⟨Set.univ, isStable_of_pathOrder_le_one (by omega), fun p hp ↦ ?_⟩
    exact ⟨_, List.getLast_mem hp.1.1, Set.mem_univ _⟩

end LabordePayanXuong
