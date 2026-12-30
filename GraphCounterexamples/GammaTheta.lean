/-
Copyright 2026 The Formal Conjectures Authors and Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The Gamma-Theta conjecture is false

Counterexample of Adamczewski and Klostermeyer (arXiv:2609.11500): the complement of the
Berlekamp-van Lint-Seidel graph `H`, a Cayley graph on `F_3^5` that is strongly regular with
parameters (243, 22, 1, 2). Only the parameters are checked by computation.

* A set dominates `Hᶜ` iff its vertices have no common neighbour in `H`; any two vertices have one,
  so the domination number is 3.
* `defend`: if no guard of a dominating triple `a, b, c` could answer an attack on `v`, the common
  neighbours of `v` with `a`, `b`, `c` would span a cube whose last corner is a common neighbour of
  `a, b, c`. So the dominating triples form an eternally secure family.
* `not_colorable`: a colour class of a 3-colouring of `H` meets every triangle once; counting walks
  of length 2 into it in two ways gives a contradiction. So the clique cover number of `Hᶜ` is not 3.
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

end EternalDomination

open EternalDomination

namespace GammaTheta
abbrev V := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
/-- The columns of a parity check matrix of the ternary Golay code, and their negatives. -/
def S : Finset V := {(1,0,0,0,0), (0,1,0,0,0), (0,0,1,0,0), (0,0,0,1,0), (0,0,0,0,1),
  (1,1,1,1,1), (0,1,2,2,1), (1,0,1,2,2), (2,1,0,1,2), (2,2,1,0,1), (1,2,2,1,0),
  (2,0,0,0,0), (0,2,0,0,0), (0,0,2,0,0), (0,0,0,2,0), (0,0,0,0,2),
  (2,2,2,2,2), (0,2,1,1,2), (2,0,2,1,1), (1,2,0,2,1), (1,1,2,0,2), (2,1,1,2,0)}

theorem S_neg : ∀ s ∈ S, -s ∈ S := by decide +kernel
theorem S_zero : (0 : V) ∉ S := by decide +kernel
theorem S_count : ∀ y : V, (S.filter (fun s => y - s ∈ S)).card =
    if y = 0 then 22 else if y ∈ S then 1 else 2 := by decide +kernel
theorem S_card : S.card = 22 := by decide +kernel
theorem three (x : V) : x + x + x = 0 := by revert x; decide +kernel

theorem S_tri : ∀ s ∈ S, ∀ t ∈ S, s + t ∈ S → s = t := by
  intro s hs t ht h
  have := S_count (s + t)
  rw [ite_eq_right (fun h0 => S_zero (by rwa [h0] at h)), ite_eq_left h] at this
  exact Finset.card_le_one.mp this.le s (by simp [hs, ht]) t (by simp [hs, ht])
theorem S_quad : ∀ s ∈ S, ∀ t ∈ S, ∀ r ∈ S, s + t - r ∈ S → s + t = 0 ∨ s = r ∨ t = r := by
  intro s hs t ht r hr h
  by_contra! hc
  obtain ⟨h0, h1, h2⟩ := hc
  have hcard := S_count (s + t)
  rw [ite_eq_right h0] at hcard
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left (by convert S_neg s hs using 1; exact eq_neg_of_add_eq_zero_left (three s))] at hcard
    exact h1 (Finset.card_le_one.mp hcard.le s (by simp [hs]) r (by simp [hr, h]))
  · have := Finset.card_le_card (show ({s, t, r} : Finset V) ⊆ _ from by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      show z ∈ S.filter (fun z => s + t - z ∈ S)
      rcases hz with rfl | rfl | rfl <;> simp [*])
    rw [hcard, Finset.card_eq_three.mpr ⟨s, t, r, hst, h1, h2, rfl⟩] at this
    split_ifs at this <;> omega

def H : SimpleGraph V where
  Adj x y := y - x ∈ S
  symm := ⟨fun x y h => by simpa using S_neg _ h⟩
  loopless := ⟨fun x h => S_zero (by simpa using h)⟩

/-- Two vertices have a common neighbour. -/
theorem common (x y : V) : ∃ w, H.Adj x w ∧ H.Adj y w := by
  have h : 0 < (S.filter (fun s => (y - x) - s ∈ S)).card := by
    rw [S_count]; split_ifs <;> norm_num
  obtain ⟨s, hs⟩ := Finset.card_pos.mp h
  rw [Finset.mem_filter] at hs
  refine ⟨x + s, by simpa [H] using hs.1, ?_⟩
  have := S_neg _ hs.2
  change x + s - y ∈ S
  convert this using 1; abel

/-- Common neighbours of `v` and `a ≠ v`: two different ones determine `a`. -/
theorem square {v a x y : V} (hva : v ≠ a) (hxy : x ≠ y) (h1 : H.Adj v x) (h2 : H.Adj x a)
    (h3 : H.Adj v y) (h4 : H.Adj y a) : a = x + y - v := by
  change _ ∈ S at h1 h2 h3 h4
  rcases S_quad _ h1 _ h2 _ h3 (by convert h4 using 1; abel) with h | h | h
  · exact absurd (by rw [← sub_eq_zero, ← neg_eq_zero, ← h]; abel) hva
  · exact absurd (sub_left_injective h) hxy
  · rw [sub_eq_iff_eq_add] at h; rw [h]; abel

/-- An edge lies in one triangle. -/
theorem tri {v a x y : V} (hva : H.Adj v a) (h1 : H.Adj v x) (h2 : H.Adj x a)
    (h3 : H.Adj v y) (h4 : H.Adj y a) : x = y := by
  by_contra hxy
  have e := square hva.ne hxy h1 h2 h3 h4
  refine hxy (sub_left_injective (S_tri _ h1 _ h3 ?_))
  have h : a - v ∈ S := hva
  rwa [e, show x + y - v - v = x - v + (y - v) by abel] at h

/-- The defender's answer: if `a, b, c` have no common neighbour, any attack can be answered. -/
theorem defend {a b c v : V} (ha : v ≠ a) (hb : v ≠ b) (hc : v ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : ∀ w, ¬ (H.Adj w a ∧ H.Adj w b ∧ H.Adj w c))
    (h1 : H.Adj v a ∨ ∃ w, H.Adj v w ∧ H.Adj w b ∧ H.Adj w c)
    (h2 : H.Adj v b ∨ ∃ w, H.Adj v w ∧ H.Adj w a ∧ H.Adj w c)
    (h3 : H.Adj v c ∨ ∃ w, H.Adj v w ∧ H.Adj w a ∧ H.Adj w b) : False := by
  rcases h1 with h1 | ⟨x, x1, x2, x3⟩ <;> rcases h2 with h2 | ⟨y, y1, y2, y3⟩ <;>
    rcases h3 with h3 | ⟨z, z1, z2, z3⟩
  · exact h v ⟨h1, h2, h3⟩
  · exact hab (tri z1 h1 z2.symm h2 z3.symm)
  · exact hac (tri y1 h1 y2.symm h3 y3.symm)
  · obtain rfl := tri h1 y1 y2 z1 z2
    exact h y ⟨y2, z3, y3⟩
  · exact hbc (tri x1 h2 x2.symm h3 x3.symm)
  · obtain rfl := tri h2 x1 x2 z1 z3
    exact h x ⟨z2, x2, x3⟩
  · obtain rfl := tri h3 x1 x3 y1 y3
    exact h x ⟨y2, x2, x3⟩
  · have xy : x ≠ y := by rintro rfl; exact h x ⟨y2, x2, x3⟩
    have xz : x ≠ z := by rintro rfl; exact h x ⟨z2, x2, x3⟩
    have yz : y ≠ z := by rintro rfl; exact h y ⟨y2, z3, y3⟩
    have ea := square ha yz y1 y2 z1 z2
    have eb := square hb xz x1 x2 z1 z3
    have ec := square hc xy x1 x3 y1 y3
    refine h (x + y + z - v - v) ⟨?_, ?_, ?_⟩ <;> apply SimpleGraph.Adj.symm
    · rw [ea]; change _ ∈ S; convert (show x - v ∈ S from x1) using 1; abel
    · rw [eb]; change _ ∈ S; convert (show y - v ∈ S from y1) using 1; abel
    · rw [ec]; change _ ∈ S; convert (show z - v ∈ S from z1) using 1; abel

/-- `H` is not 3-colourable. -/
theorem not_colorable : ¬ H.Colorable 3 := by
  rintro ⟨c⟩
  obtain ⟨f, hf⟩ : ∃ f : V → ℤ, ∀ x, f x = if c x = c 0 then 1 else 0 := ⟨_, fun _ => rfl⟩
  have h3 : ∀ x, ∀ s ∈ S, f x + f (x + s) + f (x - s) = 1 := by
    intro x s hs
    have e1 := c.valid (show H.Adj x (x + s) by simpa [H] using hs)
    have e2 := c.valid (show H.Adj x (x - s) by simpa [H] using S_neg s hs)
    have e3 := c.valid (show H.Adj (x + s) (x - s) by
      change _ ∈ S; convert hs using 1
      rw [← sub_eq_zero, ← neg_eq_zero, ← three s]; abel)
    simp only [hf]; generalize c (x + s) = p at *; generalize c (x - s) = q at *
    generalize c x = r at *; generalize c 0 = t; revert p q r t; decide
  have hn : ∀ x, ∑ s ∈ S, f (x - s) = ∑ s ∈ S, f (x + s) := fun x =>
    Finset.sum_bij' (fun s _ => -s) (fun s _ => -s) S_neg S_neg (by simp) (by simp)
      (by simp [sub_eq_add_neg])
  have hg : ∀ x, ∑ s ∈ S, f (x + s) = 11 - 11 * f x := by
    intro x
    have := Finset.sum_congr rfl (h3 x)
    simp only [Finset.sum_add_distrib, hn, Finset.sum_const, S_card] at this
    simp at this; linarith
  have h2 : ∀ x, ∑ s ∈ S, ∑ t ∈ S, f (x + s + t) = 121 + 121 * f x := by
    intro x
    simp only [hg, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, S_card]
    simp; ring
  have h2' : ∀ x, ∑ s ∈ S, ∑ t ∈ S, f (x + s + t) = 31 * f x - 11 + 2 * ∑ y, f y := by
    intro x
    have e : ∀ s ∈ S, ∑ t ∈ S, f (x + s + t) = ∑ y, if y - s ∈ S then f (x + y) else 0 := by
      intro s _
      rw [← Finset.sum_filter]
      refine Finset.sum_bij' (fun t _ => s + t) (fun y _ => y - s) ?_ ?_ ?_ ?_ ?_ <;>
        simp [add_assoc, -Finset.sum_boole]
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    have e' : ∀ y : V, ∑ s ∈ S, (if y - s ∈ S then f (x + y) else 0) =
        2 * f (x + y) + (if y = 0 then 20 * f x else 0) - (if y ∈ S then f (x + y) else 0) := by
      intro y
      rw [← Finset.sum_filter, Finset.sum_const, S_count]
      by_cases h0 : y = 0
      · subst h0; simp [S_zero]; ring
      · by_cases hS : y ∈ S <;> simp [h0, hS]; ring
    simp only [e', Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_ite_mem, Finset.univ_inter, hg,
      show ∑ y, f (x + y) = ∑ y, f y from Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl]
    simp; ring
  have k := fun x => (h2 x).symm.trans (h2' x)
  have k0 := k 0
  have k1 := k (0 + (1,0,0,0,0))
  have hv := c.valid (show H.Adj 0 (0 + (1,0,0,0,0)) by change _ ∈ S; decide +kernel)
  have f0 : f 0 = 1 := by simp [hf]
  have f1 : f (0 + (1,0,0,0,0)) = 0 := by rw [hf]; exact ite_eq_right hv.symm
  rw [f0] at k0; rw [f1] at k1; omega

/-- `D` dominates the complement of `H` iff its vertices have no common neighbour in `H`. -/
theorem dom_iff (D : Finset V) : Hᶜ.IsDominating D ↔ ∀ w, ∃ u ∈ D, ¬ H.Adj w u := by
  refine forall_congr' fun w => ⟨?_, ?_⟩
  · rintro (h | ⟨u, hu, h⟩)
    · exact ⟨w, h, H.irrefl⟩
    · exact ⟨u, hu, h.2⟩
  · rintro ⟨u, hu, h⟩
    by_cases e : w = u
    · exact Or.inl (e ▸ hu)
    · exact Or.inr ⟨u, hu, e, h⟩

/-- Fewer than three vertices do not dominate. -/
theorem three_le {D : Finset V} (hD : Hᶜ.IsDominating D) : 3 ≤ D.card := by
  by_contra! hlt
  obtain ⟨x, y, h⟩ : ∃ x y, D ⊆ {x, y} := by
    interval_cases hc : D.card
    · exact ⟨0, 0, by simp [Finset.card_eq_zero.mp hc]⟩
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc; exact ⟨x, x, by simp⟩
    · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.mp hc; exact ⟨x, y, subset_rfl⟩
  obtain ⟨w, hx, hy⟩ := common x y
  obtain ⟨u, hu, hw⟩ := (dom_iff D).mp hD w
  rcases Finset.mem_insert.mp (h hu) with rfl | h'
  · exact hw hx.symm
  · rw [Finset.mem_singleton] at h'; subst h'; exact hw hy.symm

/-- The dominating triples form an eternally secure family. -/
theorem family : IsEternalFamily Hᶜ {D | D.card = 3 ∧ Hᶜ.IsDominating D} := by
  rintro D ⟨h3, hD⟩ v hv
  rw [dom_iff] at hD
  by_contra! hc
  have key : ∀ u ∈ D, H.Adj v u ∨ ∃ w, H.Adj v w ∧ ∀ z ∈ D.erase u, H.Adj w z := by
    intro u hu
    by_contra! hn
    have huv : u ≠ v := fun e => hv (e ▸ hu)
    refine hc u hu ⟨huv, fun h => hn.1 h.symm⟩ ⟨?_, (dom_iff _).mpr fun w => ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => hv (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hu, h3]
    · by_cases hw : H.Adj v w
      · obtain ⟨z, hz, h⟩ := hn.2 w hw
        exact ⟨z, Finset.mem_insert_of_mem hz, h⟩
      · exact ⟨v, Finset.mem_insert_self _ _, fun h => hw h.symm⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  refine defend hv.1 hv.2.1 hv.2.2 hab hac hbc (fun w h => ?_) ?_ ?_ ?_
  · obtain ⟨u, hu, h'⟩ := hD w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> tauto
  · exact (key a (by simp)).imp_right fun ⟨w, h, h'⟩ =>
      ⟨w, h, h' b (by simp [hab.symm]), h' c (by simp [hac.symm])⟩
  · exact (key b (by simp)).imp_right fun ⟨w, h, h'⟩ =>
      ⟨w, h, h' a (by simp [hab]), h' c (by simp [hbc.symm])⟩
  · exact (key c (by simp)).imp_right fun ⟨w, h, h'⟩ =>
      ⟨w, h, h' a (by simp [hac]), h' b (by simp [hbc])⟩

/-- A triangle of `H` dominates the complement. -/
theorem exists_triple : ∃ D : Finset V, D.card = 3 ∧ Hᶜ.IsDominating D := by
  let s : V := (1,0,0,0,0)
  have h1 : H.Adj 0 s := by change _ ∈ S; decide +kernel
  have h2 : H.Adj 0 (-s) := by change _ ∈ S; decide +kernel
  have h3 : H.Adj s (-s) := by change _ ∈ S; decide +kernel
  refine ⟨{0, s, -s}, Finset.card_eq_three.mpr ⟨_, _, _, h1.ne, h2.ne, h3.ne, rfl⟩,
    (dom_iff _).mpr fun w => ?_⟩
  by_contra! h
  have := tri h1 (h 0 (by simp)).symm (h s (by simp)) h2 h3.symm
  exact H.irrefl (this ▸ h (-s) (by simp))

theorem eternal_dominating {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {F : Set (Finset W)} (hF : IsEternalFamily G F) {D : Finset W} (hD : D ∈ F) :
    G.IsDominating D := fun v => by
  by_cases hv : v ∈ D
  · exact Or.inl hv
  · obtain ⟨u, hu, h, -⟩ := hF D hD v hv
    exact Or.inr ⟨u, hu, h.symm⟩

theorem gamma : Hᶜ.dominationNumber = 3 := by
  obtain ⟨D, h3, hD⟩ := exists_triple
  refine le_antisymm (Nat.sInf_le ⟨D, hD, h3⟩) (le_csInf ⟨3, D, hD, h3⟩ ?_)
  rintro _ ⟨E, hE, rfl⟩
  exact three_le hE

theorem gamma_infty : eternalDominationNumber Hᶜ = 3 := by
  obtain ⟨D, h3, hD⟩ := exists_triple
  refine le_antisymm (Nat.sInf_le ⟨_, family, D, ⟨h3, hD⟩, h3⟩)
    (le_csInf ⟨3, _, family, D, ⟨h3, hD⟩, h3⟩ ?_)
  rintro _ ⟨F, hF, E, hE, rfl⟩
  exact three_le (eternal_dominating hF hE)

/-- The Gamma-Theta conjecture is false. -/
theorem main : ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.dominationNumber = eternalDominationNumber G →
      (eternalDominationNumber G : ℕ∞) = Gᶜ.chromaticNumber := by
  intro h
  have := h V Hᶜ (gamma.trans gamma_infty.symm)
  rw [gamma_infty, compl_compl] at this
  exact not_colorable (chromaticNumber_le_iff_colorable.mp this.symm.le)

end GammaTheta
