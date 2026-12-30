/-
Copyright 2026 The Formal Conjectures Authors and Bora Berk Akdeniz.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The counterexamples of Ai, Wang and Zhao to the Laborde-Payan-Xuong conjecture

Write `l = m + 12` with `m ≥ 16`. The digraph `D m` has a directed path of `l` vertices, the spine,
and one block for every spine vertex `z_i`. A block consists of a fixed gadget on 14 vertices, which
contains a directed triangle, and a directed path cut into two parts `L` and `R`. Arcs join `z_i` to
every vertex of its block except the three vertices of the triangle.

* `path_le`: every directed path has at most `l` vertices.
* `exists_long`: for each vertex `j` of the triangle, the block has a path with `l` vertices whose
  only triangle vertices differ from `j`.
* `no_stable`: a stable set that meets the spine contains some `z_i`, so in block `i` it has at most
  one vertex, on the triangle, and it misses one of the paths of `exists_long`.

The only computation is `chk_true`: a search through all paths of the gadget that start in
`{6, 7, 8}`, checked by the kernel, together with small facts about the gadget.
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

/-- The set in the definition of `pathOrder` is bounded, so `pathOrder` is a maximum. -/
theorem length_le_pathOrder [Finite V] {D : Digraph V} {A : Set V} {p : List V}
    (hp : IsDipath D p) (hA : ∀ v ∈ p, v ∈ A) : p.length ≤ pathOrder D A := by
  have := Fintype.ofFinite V
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨p, hp, hA, rfl⟩
  rintro _ ⟨q, hq, -, rfl⟩
  exact hq.2.1.length_le_card

theorem pathOrder_le {D : Digraph V} {A : Set V} {n : ℕ}
    (h : ∀ p, IsDipath D p → (∀ v ∈ p, v ∈ A) → p.length ≤ n) : pathOrder D A ≤ n := by
  apply csSup_le'
  rintro _ ⟨p, hp, hA, rfl⟩
  exact h p hp hA

/-- A longest directed path has `pathOrder D Set.univ` vertices. -/
theorem IsLongestDipath.length_eq [Finite V] {D : Digraph V} {p : List V}
    (hp : IsLongestDipath D p) : p.length = pathOrder D Set.univ :=
  le_antisymm (length_le_pathOrder hp.1 fun _ _ ↦ Set.mem_univ _)
    (pathOrder_le fun q hq _ ↦ hp.2 q hq)

/-- A set inducing paths of at most one vertex is stable. -/
theorem isStable_of_pathOrder_le_one [Finite V] {D : Digraph V} {A : Set V}
    (h : pathOrder D A ≤ 1) : IsStable D A := by
  intro u hu v hv huv hadj
  have := length_le_pathOrder (D := D) (A := A) (p := [u, v]) (by simp [IsDipath, huv, hadj])
    (by simp [hu, hv])
  simp at this
  omega

variable {W : Type*}

/-! ### The gadget: `t = 0,1,2`, `u = 3,4,5`, `x = 6,7,8`, `w = 9,10,11`, `p = 12`, `p' = 13` -/

def nb : Fin 14 → List (Fin 14) :=
  ![[1, 3], [2, 4], [0, 5], [1, 7], [2, 8], [0, 6], [3, 9], [4, 10], [5, 11],
    [7, 12], [8, 12], [6, 12], [13], [9, 10, 11]]

/-- Every path that continues the path with vertices `vis`, last vertex `v` and `n` vertices has at
most `12` vertices, and ends in `{0, 1, 2}` if it has `12`. -/
def chk : ℕ → List (Fin 14) → ℕ → Fin 14 → Bool
  | 0, _, _, _ => false
  | f + 1, vis, n, v => decide (n ≤ 12 ∧ (n = 12 → v.1 < 3)) &&
      (nb v).all fun w ↦ decide (w ∈ vis) || chk f (w :: vis) (n + 1) w

theorem chk_sound (q : List (Fin 14)) : ∀ (f : ℕ) (vis : List (Fin 14)) (n : ℕ) (v : Fin 14),
    chk f vis n v = true → (v :: q).IsChain (fun a b ↦ b ∈ nb a) → q.Nodup → (∀ w ∈ q, w ∉ vis) →
    n + q.length ≤ 12 ∧ (n + q.length = 12 → ((v :: q).getLast (by simp)).1 < 3) := by
  induction q with
  | nil =>
    intro f vis n v h _ _ _
    cases f with
    | zero => simp [chk] at h
    | succ f => simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h; simpa using h.1
  | cons w q ih =>
    intro f vis n v h hc hn hv
    cases f with
    | zero => simp [chk] at h
    | succ f =>
      simp only [chk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rw [List.isChain_cons_cons] at hc
      rw [List.nodup_cons] at hn
      have h2 := (h.2 w hc.1).resolve_left (hv w (by simp))
      have := ih f (w :: vis) (n + 1) w h2 hc.2 hn.2 (by
        intro x hx hx'
        rcases List.mem_cons.1 hx' with rfl | hx'
        · exact hn.1 hx
        · exact hv x (by simp [hx]) hx')
      simp only [List.length_cons, List.getLast_cons_cons]
      constructor
      · omega
      · intro h12; exact this.2 (by omega)

theorem chk_true : ∀ v : Fin 14, 6 ≤ v.1 → v.1 ≤ 8 → chk 14 [v] 1 v = true := by decide +kernel

theorem gadget {v : Fin 14} {q : List (Fin 14)} (h6 : 6 ≤ v.1) (h8 : v.1 ≤ 8)
    (hc : (v :: q).IsChain (fun a b ↦ b ∈ nb a)) (hn : (v :: q).Nodup) :
    (v :: q).length ≤ 12 ∧ ((v :: q).length = 12 → ((v :: q).getLast (by simp)).1 < 3) := by
  rw [List.nodup_cons] at hn
  have := chk_sound q 14 [v] 1 v (chk_true v h6 h8) hc hn.2 (by
    intro w hw h; simp at h; exact hn.1 (h ▸ hw))
  simp only [List.length_cons]
  exact ⟨by omega, fun h ↦ this.2 (by omega)⟩

/-! ### A block without its spine vertex -/

variable {m : ℕ}

/-- `inr s` is the vertex `s` of the path `L` if `s < c`, and of the path `R` if `c ≤ s`. -/
def hAdj (c : ℕ) : Fin 14 ⊕ Fin m → Fin 14 ⊕ Fin m → Prop
  | .inl a, .inl b => b ∈ nb a
  | .inl a, .inr s => a.1 < 3 ∧ s.1 = c
  | .inr s, .inl b => s.1 + 1 = c ∧ 6 ≤ b.1 ∧ b.1 ≤ 8
  | .inr s, .inr s' => s'.1 = s.1 + 1 ∧ s'.1 ≠ c

def toZ (c : ℕ) : Fin 14 ⊕ Fin m → Prop
  | .inl a => 3 ≤ a.1
  | .inr s => s.1 < c

def fromZ (c : ℕ) : Fin 14 ⊕ Fin m → Prop
  | .inl _ => False
  | .inr s => c ≤ s.1

theorem rel_of_append {α : Type*} {R : α → α → Prop} {A B : List α} {b : α}
    (h : (A ++ b :: B).IsChain R) (hA : A ≠ []) : R (A.getLast hA) b :=
  (List.isChain_append.1 h).2.2 _ (by simp [List.getLast?_eq_getLast_of_ne_nil hA]) _ (by simp)

theorem split {α : Type*} {R : α → α → Prop} (P : α → Prop)
    (hP : ∀ x y, ¬ P x → R x y → ¬ P y) (p : List α) (hp : p.IsChain R) :
    ∃ A B, p = A ++ B ∧ (∀ a ∈ A, P a) ∧ (∀ b ∈ B, ¬ P b) := by
  induction p with
  | nil => exact ⟨[], [], by simp⟩
  | cons x p ih =>
    obtain ⟨A, B, rfl, hA, hB⟩ := ih hp.tail
    by_cases hx : P x
    · exact ⟨x :: A, B, by simp, by simpa [hx] using hA, hB⟩
    · refine ⟨[], x :: (A ++ B), by simp, by simp, ?_⟩
      cases A with
      | nil => simpa [hx] using hB
      | cons a A =>
        simp only [List.cons_append, List.isChain_cons_cons] at hp
        exact absurd (hA a (by simp)) (hP _ _ hx hp.1)

theorem length_le_of_inr {c d : ℕ} {A : List (Fin 14 ⊕ Fin m)} (hn : A.Nodup)
    (h : ∀ a ∈ A, ∃ s : Fin m, a = .inr s ∧ c ≤ s.1 ∧ s.1 < d) : A.length ≤ d - c := by
  classical
  let f : Fin 14 ⊕ Fin m → ℕ := Sum.elim (fun _ ↦ 0) (fun s ↦ s.1)
  have h1 : (A.map f).Nodup := by
    refine List.Nodup.map_on ?_ hn
    intro x hx y hy hxy
    obtain ⟨s, rfl, -⟩ := h x hx
    obtain ⟨t, rfl, -⟩ := h y hy
    simpa [f, Fin.ext_iff] using hxy
  have h2 : (A.map f).toFinset ⊆ Finset.Ico c d := by
    intro n hn
    simp only [List.mem_toFinset, List.mem_map] at hn
    obtain ⟨x, hx, rfl⟩ := hn
    obtain ⟨s, rfl, h1, h2⟩ := h x hx
    simp [f, h1, h2]
  have := Finset.card_le_card h2
  rwa [List.toFinset_card_of_nodup h1, List.length_map, Nat.card_Ico] at this

/-- Paths of a block: `L` part, gadget part, `R` part. -/
theorem parts {c : ℕ} {p : List (Fin 14 ⊕ Fin m)} (hn : p.Nodup)
    (hc : p.IsChain (hAdj c)) : ∃ (A : List (Fin 14 ⊕ Fin m)) (q : List (Fin 14)) (C : List (Fin 14 ⊕ Fin m)),
      p = A ++ (q.map .inl ++ C) ∧ (∀ a ∈ A, ∃ s : Fin m, a = .inr s ∧ s.1 < c) ∧
      (∀ a ∈ C, ∃ s : Fin m, a = .inr s ∧ c ≤ s.1) ∧ A.length ≤ c ∧ C.length ≤ m - c ∧
      q.length ≤ 14 ∧ (A ≠ [] → q.length ≤ 12 ∧ ∀ h : q ≠ [], q.length = 12 → (q.getLast h).1 < 3) := by
  obtain ⟨A, E, rfl, hA, hE⟩ := split (R := hAdj c) (fun x ↦ ∃ s : Fin m, x = .inr s ∧ s.1 < c) (by
    rintro (a | s) (b | t) hx h <;> simp_all [hAdj]; omega) p hc
  obtain ⟨B, C, rfl, hB, hC⟩ := split (R := hAdj c) (fun x ↦ ∃ a : Fin 14, x = .inl a ∨
      ∃ s : Fin m, x = .inr s ∧ s.1 < c) (by
    rintro (a | s) (b | t) hx h <;> simp_all [hAdj] <;> omega) E hc.right_of_append
  have hB' : ∀ b ∈ B, ∃ a : Fin 14, b = .inl a := by
    intro b hb
    obtain ⟨a, h | h⟩ := hB b hb
    · exact ⟨a, h⟩
    · exact absurd h (hE b (by simp [hb]))
  obtain ⟨q, rfl⟩ : ∃ q : List (Fin 14), B = q.map .inl := by
    clear hB hE hc hn
    induction B with
    | nil => exact ⟨[], rfl⟩
    | cons b B ih =>
      obtain ⟨a, rfl⟩ := hB' b (by simp)
      obtain ⟨q, rfl⟩ := ih fun b hb ↦ hB' b (by simp [hb])
      exact ⟨a :: q, rfl⟩
  have hC' : ∀ a ∈ C, ∃ s : Fin m, a = .inr s ∧ c ≤ s.1 := by
    rintro (a | s) hs
    · exact absurd ⟨a, .inl rfl⟩ (hC _ hs)
    · refine ⟨s, rfl, ?_⟩
      by_contra h
      exact hC _ hs ⟨0, .inr ⟨s, rfl, by omega⟩⟩
  have hnB := (hn.of_append_right).of_append_left
  have hnq : q.Nodup := hnB.of_map _
  have hcq : q.IsChain (fun a b ↦ b ∈ nb a) := by
    have := hc.right_of_append.left_of_append
    rw [List.isChain_map] at this
    exact this
  refine ⟨A, q, C, rfl, hA, hC', ?_, ?_, ?_, ?_⟩
  · simpa using length_le_of_inr (c := 0) (d := c) hn.of_append_left (by simpa using hA)
  · refine length_le_of_inr hn.of_append_right.of_append_right fun a ha ↦ ?_
    obtain ⟨s, rfl, h⟩ := hC' a ha
    exact ⟨s, rfl, h, s.2⟩
  · simpa using hnq.length_le_card
  · intro hA0
    cases q with
    | nil => simp
    | cons v q =>
      have h1 : hAdj c (A.getLast hA0) (.inl v) := by
        rw [List.isChain_append] at hc
        exact hc.2.2 _ (List.getLast?_eq_getLast_of_ne_nil hA0 ▸ rfl) _ (by simp)
      obtain ⟨s, hs, -⟩ := hA _ (List.getLast_mem hA0)
      rw [hs] at h1
      have := gadget h1.2.1 h1.2.2 hcq hnq
      exact ⟨this.1, fun _ ↦ this.2⟩

theorem block_le {c : ℕ} (h3 : 3 ≤ c) (hcm : c ≤ m) {p : List (Fin 14 ⊕ Fin m)} (hn : p.Nodup)
    (hc : p.IsChain (hAdj c)) : p.length ≤ m + 12 := by
  obtain ⟨A, q, C, rfl, -, -, hA, hC, hq, h⟩ := parts hn hc
  simp only [List.length_append, List.length_map]
  by_cases hA0 : A = []
  · subst hA0; simp; omega
  · have := (h hA0).1; omega

theorem block_last {c : ℕ} (h3 : 3 ≤ c) (hcm : c ≤ m) {p : List (Fin 14 ⊕ Fin m)} (hn : p.Nodup)
    (hc : p.IsChain (hAdj c)) (hz : ∀ x ∈ p.getLast?, toZ c x) : p.length ≤ c + 11 := by
  obtain ⟨A, q, C, rfl, hA', hC', hA, hC, hq, h⟩ := parts hn hc
  have hC0 : C = [] := by
    by_contra h0
    obtain ⟨s, hs, hs'⟩ := hC' _ (List.getLast_mem h0)
    have := hz (.inr s) (by
      rw [List.getLast?_append_of_ne_nil _ (by simp [h0]), List.getLast?_append_of_ne_nil _ h0,
        List.getLast?_eq_getLast_of_ne_nil h0, hs]; rfl)
    simp only [toZ] at this
    omega
  subst hC0
  simp only [List.length_append, List.length_map, List.append_nil] at *
  by_cases hA0 : A = []
  · subst hA0; simp; omega
  · by_cases hq0 : q = []
    · subst hq0; simp; omega
    · have h1 := h hA0
      have : toZ (m := m) c (.inl (q.getLast hq0)) := hz _ (by
        rw [List.getLast?_append_of_ne_nil _ (by simp [hq0]), List.getLast?_map,
          List.getLast?_eq_getLast_of_ne_nil hq0]; rfl)
      simp only [toZ] at this
      have h2 := h1.2 hq0
      by_cases h12 : q.length = 12
      · have := h2 h12; omega
      · omega

theorem block_head {c : ℕ} (hcm : c ≤ m) {p : List (Fin 14 ⊕ Fin m)} (hn : p.Nodup)
    (hc : p.IsChain (hAdj c)) (hz : ∀ x ∈ p.head?, fromZ c x) : p.length ≤ m - c := by
  obtain ⟨A, q, C, rfl, hA', hC', hA, hC, hq, h⟩ := parts hn hc
  cases A with
  | cons a A =>
    obtain ⟨s, rfl, hs⟩ := hA' a (by simp)
    have := hz (.inr s) (by simp)
    simp only [fromZ] at this; omega
  | nil =>
    cases q with
    | cons v q => exact (hz (.inl v) (by simp)).elim
    | nil => simpa using hC

/-- The paths `Q_j` of the gadget. -/
def Q : Fin 3 → Fin 12 → Fin 14 :=
  ![![8, 11, 12, 13, 9, 7, 4, 2, 5, 6, 3, 1], ![6, 9, 12, 13, 10, 8, 5, 0, 3, 7, 4, 2],
    ![7, 10, 12, 13, 11, 6, 3, 1, 4, 8, 5, 0]]

theorem Q_inj : ∀ j a b, Q j a = Q j b → a = b := by decide +kernel
theorem Q_adj : ∀ j (a b : Fin 12), b.1 = a.1 + 1 → Q j b ∈ nb (Q j a) := by decide +kernel
theorem Q_first : ∀ j (a : Fin 12), a.1 = 0 → 6 ≤ (Q j a).1 ∧ (Q j a).1 ≤ 8 := by decide +kernel
theorem Q_last : ∀ j (a : Fin 12), a.1 = 11 → (Q j a).1 < 3 := by decide +kernel
theorem Q_avoid : ∀ (j : Fin 3) a, (Q j a).1 ≠ j.1 := by decide +kernel

def longFun (c : ℕ) (h3 : 3 ≤ c) (hcm : c ≤ m) (j : Fin 3) (n : Fin (m + 12)) : Fin 14 ⊕ Fin m :=
  if h : n.1 < c ∧ n.1 < m then .inr ⟨n.1, h.2⟩
  else if h' : n.1 < c + 12 ∧ c ≤ n.1 then .inl (Q j ⟨n.1 - c, by omega⟩)
  else .inr ⟨n.1 - 12, by omega⟩

theorem exists_long {c : ℕ} (h3 : 3 ≤ c) (hcm : c ≤ m) (j : Fin 3) :
    ∃ p : List (Fin 14 ⊕ Fin m), p.Nodup ∧ p.IsChain (hAdj c) ∧ p.length = m + 12 ∧
      ∀ a : Fin 14, .inl a ∈ p → a.1 ≠ j.1 := by
  refine ⟨List.ofFn (longFun c h3 hcm j), ?_, ?_, by simp, ?_⟩
  · rw [List.nodup_ofFn]
    intro a b hab
    unfold longFun at hab
    split_ifs at hab <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.mk.injEq] at hab
    all_goals first
      | (have := congrArg Fin.val (Q_inj _ _ _ hab); simp at this; ext; omega)
      | (ext; omega)
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, longFun]
    split_ifs <;> simp only [hAdj, true_and]
    all_goals first
      | omega
      | (exact Q_adj _ _ _ (by simp; omega))
      | (exact ⟨by omega, Q_first _ _ (by simp; omega)⟩)
      | (exact ⟨Q_last _ _ (by simp; omega), by omega⟩)
  · intro a ha
    simp only [List.mem_ofFn, longFun] at ha
    obtain ⟨n, hn⟩ := ha
    split_ifs at hn
    simp only [Sum.inl.injEq] at hn
    exact hn ▸ Q_avoid _ _

/-! ### The digraph -/

/-- The number of vertices of the path `L` in block `i`; here `l = m + 12`. -/
def cc (i : Fin (m + 12)) : ℕ := max (i.1 + 1) (m + 12 - i.1) - 12

/-- Block `i` has the orientation of the gadget (`true`) or the reversed one. -/
def right (i : Fin (m + 12)) : Bool := decide (m + 12 ≤ 2 * i.1 + 1)

def blk (i : Fin (m + 12)) (x y : Fin 14 ⊕ Fin m) : Prop :=
  if right i then hAdj (cc i) x y else hAdj (cc i) y x

theorem blk_right {i : Fin (m + 12)} (h : right i = true) : blk i = hAdj (cc i) := by
  funext x y; simp [blk, h]

theorem blk_left {i : Fin (m + 12)} (h : right i = false) :
    blk i = fun x y ↦ hAdj (cc i) y x := by
  funext x y; simp [blk, h]

def bTo (i : Fin (m + 12)) (x : Fin 14 ⊕ Fin m) : Prop :=
  if right i then toZ (cc i) x else fromZ (cc i) x

def bFrom (i : Fin (m + 12)) (x : Fin 14 ⊕ Fin m) : Prop :=
  if right i then fromZ (cc i) x else toZ (cc i) x

abbrev Vert (m : ℕ) := Fin (m + 12) × Option (Fin 14 ⊕ Fin m)

def adj : Vert m → Vert m → Prop
  | (i, none), (j, none) => j.1 = i.1 + 1
  | (i, some x), (j, some y) => i = j ∧ blk i x y
  | (i, some x), (j, none) => i = j ∧ bTo i x
  | (i, none), (j, some y) => i = j ∧ bFrom i y

def D (m : ℕ) : Digraph (Vert m) := ⟨adj⟩

theorem cc_bounds (hm : 16 ≤ m) (i : Fin (m + 12)) : 3 ≤ cc i ∧ cc i ≤ m := by
  unfold cc; omega

theorem blk_le (hm : 16 ≤ m) (i : Fin (m + 12)) {p : List (Fin 14 ⊕ Fin m)} (hn : p.Nodup)
    (hc : p.IsChain (blk i)) : p.length ≤ m + 12 := by
  obtain ⟨h3, h4⟩ := cc_bounds hm i
  cases hr : right i
  · have := block_le h3 h4 (p := p.reverse) (by simpa using hn)
      (by rw [List.isChain_reverse]; rwa [blk_left hr] at hc)
    simpa using this
  · exact block_le h3 h4 hn (by rwa [blk_right hr] at hc)

theorem blk_last (hm : 16 ≤ m) (i : Fin (m + 12)) {p : List (Fin 14 ⊕ Fin m)} (hn : p.Nodup)
    (hc : p.IsChain (blk i)) (hz : ∀ x ∈ p.getLast?, bTo i x) : p.length ≤ i.1 := by
  obtain ⟨h3, h4⟩ := cc_bounds hm i
  cases hr : right i
  · have := block_head h4 (p := p.reverse) (by simpa using hn)
      (by rw [List.isChain_reverse]; rwa [blk_left hr] at hc)
      (by simpa [bTo, hr] using hz)
    simp [right, cc] at *; omega
  · have := block_last h3 h4 hn (by rwa [blk_right hr] at hc) (by simpa [bTo, hr] using hz)
    simp [right, cc] at *; omega

theorem blk_head (hm : 16 ≤ m) (i : Fin (m + 12)) {p : List (Fin 14 ⊕ Fin m)} (hn : p.Nodup)
    (hc : p.IsChain (blk i)) (hz : ∀ x ∈ p.head?, bFrom i x) : p.length ≤ m + 11 - i.1 := by
  obtain ⟨h3, h4⟩ := cc_bounds hm i
  cases hr : right i
  · have := block_last h3 h4 (p := p.reverse) (by simpa using hn)
      (by rw [List.isChain_reverse]; rwa [blk_left hr] at hc)
      (by simpa [bFrom, hr] using hz)
    simp [right, cc] at *; omega
  · have := block_head h4 hn (by rwa [blk_right hr] at hc) (by simpa [bFrom, hr] using hz)
    simp [right, cc] at *; omega

/-- A path that avoids the spine stays in one block. -/
theorem same_block (i : Fin (m + 12)) (x : Fin 14 ⊕ Fin m) (p : List (Vert m))
    (hc : ((i, some x) :: p).IsChain adj) (hp : ∀ v ∈ p, v.2 ≠ none) :
    ∃ q : List (Fin 14 ⊕ Fin m), (i, some x) :: p = (x :: q).map (fun y ↦ (i, some y)) ∧
      (x :: q).IsChain (blk i) := by
  induction p generalizing x with
  | nil => exact ⟨[], by simp⟩
  | cons v p ih =>
    obtain ⟨j, _ | y⟩ := v
    · exact absurd rfl (hp _ List.mem_cons_self)
    · rw [List.isChain_cons_cons] at hc
      obtain ⟨rfl, h⟩ := hc.1
      obtain ⟨q, hq, hq'⟩ := ih y hc.2 fun v hv ↦ hp v (by simp [hv])
      exact ⟨y :: q, by rw [hq]; simp, by rw [List.isChain_cons_cons]; exact ⟨h, hq'⟩⟩

/-- A path that starts on the spine at `z_i` has at most `l - i` vertices. -/
theorem spine_le (hm : 16 ≤ m) (p : List (Vert m)) (i : Fin (m + 12))
    (hc : ((i, none) :: p).IsChain adj) (hn : ((i, none) :: p).Nodup) :
    p.length + 1 ≤ m + 12 - i.1 := by
  induction p generalizing i with
  | nil => simp; omega
  | cons v p ih =>
    rw [List.isChain_cons_cons] at hc
    obtain ⟨j, _ | y⟩ := v
    · have h1 : j.1 = i.1 + 1 := hc.1
      have := ih j hc.2 (List.nodup_cons.1 hn).2
      simp only [List.length_cons]; omega
    · obtain ⟨rfl, h⟩ := hc.1
      have key : ∀ v ∈ p, v.2 ≠ none := by
        -- the first spine vertex after `y` would be `z_i` again
        by_contra! hcon
        obtain ⟨A, B, hAB, hA, hB⟩ : ∃ A B, p = A ++ B ∧ (∀ a ∈ A, a.2 ≠ none) ∧
            ∃ k C, B = (k, none) :: C := by
          clear ih hc hn
          induction p with
          | nil => simp at hcon
          | cons w p ih' =>
            obtain ⟨k, _ | w⟩ := w
            · exact ⟨[], _, rfl, by simp, k, p, rfl⟩
            · obtain ⟨A, B, rfl, hA, hB⟩ := ih' (by simpa using hcon)
              exact ⟨(k, some w) :: A, B, rfl, by simpa using hA, hB⟩
        obtain ⟨k, C, rfl⟩ := hB
        subst hAB
        have hc2 := hc.2
        rw [← List.cons_append] at hc2
        obtain ⟨q, hq, -⟩ := same_block i y A hc2.left_of_append hA
        rw [hq] at hc2
        have := rel_of_append hc2 (by simp)
        rw [List.getLast_map] at this
        obtain ⟨rfl, -⟩ := this
        simp at hn
      obtain ⟨q, hq, hq'⟩ := same_block i y p hc.2 key
      have hnq : (y :: q).Nodup := by
        have := (List.nodup_cons.1 hn).2
        rw [hq] at this
        exact this.of_map _
      have h1 := blk_head hm i hnq hq' (by simpa using h)
      have h2 := congrArg List.length hq
      simp only [List.length_cons, List.length_map] at h1 h2 ⊢
      omega

theorem path_le (hm : 16 ≤ m) (p : List (Vert m)) (hc : p.IsChain adj) (hn : p.Nodup) :
    p.length ≤ m + 12 := by
  obtain ⟨A, B, rfl, hA, hB⟩ : ∃ A B, p = A ++ B ∧ (∀ a ∈ A, a.2 ≠ none) ∧
      (B = [] ∨ ∃ k C, B = (k, none) :: C) := by
    clear hc hn
    induction p with
    | nil => exact ⟨[], [], by simp⟩
    | cons w p ih' =>
      obtain ⟨k, _ | w⟩ := w
      · exact ⟨[], _, rfl, by simp, .inr ⟨k, p, rfl⟩⟩
      · obtain ⟨A, B, rfl, hA, hB⟩ := ih'
        exact ⟨(k, some w) :: A, B, rfl, by simpa using hA, hB⟩
  cases A with
  | nil =>
    obtain rfl | ⟨k, C, rfl⟩ := hB
    · simp
    · have := spine_le hm C k (by simpa using hc) (by simpa using hn)
      simp only [List.nil_append, List.length_cons]; omega
  | cons v A =>
    obtain ⟨i, _ | x⟩ := v
    · exact absurd rfl (hA _ List.mem_cons_self)
    obtain ⟨q, hq, hq'⟩ := same_block i x A hc.left_of_append fun v hv ↦ hA v (by simp [hv])
    rw [hq] at hc hn ⊢
    have hnq : (x :: q).Nodup := hn.of_append_left.of_map _
    obtain rfl | ⟨k, C, rfl⟩ := hB
    · simpa using blk_le hm i hnq hq'
    · have h1 := rel_of_append hc (by simp)
      rw [List.getLast_map] at h1
      obtain ⟨rfl, h1⟩ := h1
      have h2 := blk_last hm i hnq hq' (by
        intro y hy
        rw [List.getLast?_eq_getLast_of_ne_nil (by simp)] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        exact hy ▸ h1)
      have h3 := spine_le hm C i hc.right_of_append hn.of_append_right
      simp only [List.length_append, List.length_map, List.length_cons] at h2 h3 ⊢
      omega

theorem D_oriented (u v : Vert m) (h : (D m).Adj u v) : ¬ (D m).Adj v u := by
  have hnb : ∀ a b : Fin 14, b ∈ nb a → a ∉ nb b := by decide +kernel
  have hh : ∀ c (x y : Fin 14 ⊕ Fin m), hAdj c x y → ¬ hAdj c y x := by
    rintro c (a | s) (b | t) h h' <;> simp only [hAdj] at h h'
    · exact hnb _ _ h h'
    all_goals omega
  have hz : ∀ c (x : Fin 14 ⊕ Fin m), toZ c x → ¬ fromZ c x := by
    rintro c (a | s) h h' <;> simp only [toZ, fromZ] at h h'
    omega
  obtain ⟨i, _ | x⟩ := u <;> obtain ⟨j, _ | y⟩ := v <;> intro h' <;>
    simp only [D, adj] at h h'
  · omega
  · obtain ⟨rfl, h⟩ := h
    have h' := h'.2
    unfold bTo at h'; unfold bFrom at h
    split_ifs at h h' <;> exact hz _ _ (by assumption) (by assumption)
  · obtain ⟨rfl, h⟩ := h
    have h' := h'.2
    unfold bTo at h; unfold bFrom at h'
    split_ifs at h h' <;> exact hz _ _ (by assumption) (by assumption)
  · obtain ⟨rfl, h⟩ := h
    have h' := h'.2
    unfold blk at h h'
    split_ifs at h h' <;> exact hh _ _ _ h h'

/-- The spine. -/
theorem spine_path : IsDipath (D m) (List.ofFn fun i : Fin (m + 12) ↦ ((i, none) : Vert m)) := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.nodup_ofFn]; intro a b h; simpa using h
  · rw [List.isChain_iff_getElem]; intro i hi; simp only [List.getElem_ofFn]; rfl

theorem isLongest (hm : 16 ≤ m) {p : List (Vert m)} (hp : IsDipath (D m) p)
    (h : p.length = m + 12) : IsLongestDipath (D m) p :=
  ⟨hp, fun q hq ↦ h ▸ path_le hm q hq.2.2 hq.2.1⟩

theorem no_stable (hm : 16 ≤ m) : ¬ ∃ S, IsStable (D m) S ∧ MeetsLongestDipaths (D m) S := by
  rintro ⟨S, hS, hM⟩
  obtain ⟨v, hv, hvS⟩ := hM _ (isLongest hm spine_path (by simp))
  simp only [List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  -- a vertex of `S` in block `i` lies in the triangle
  have h1 : ∀ x, (i, some x) ∈ S → ∃ a : Fin 14, x = .inl a ∧ a.1 < 3 := by
    intro x hx
    have ha : ¬ bTo i x := fun h ↦ hS hx hvS (by simp) ⟨rfl, h⟩
    have hb : ¬ bFrom i x := fun h ↦ hS hvS hx (by simp) ⟨rfl, h⟩
    obtain a | s := x
    · refine ⟨a, rfl, ?_⟩
      unfold bTo at ha; unfold bFrom at hb
      split_ifs at ha hb <;> simp only [toZ] at ha hb <;> omega
    · unfold bTo at ha; unfold bFrom at hb
      split_ifs at ha hb <;> simp only [toZ, fromZ] at ha hb <;> omega
  -- and there is at most one
  have htri : ∀ a b : Fin 14, a.1 < 3 → b.1 < 3 → a ≠ b → b ∈ nb a ∨ a ∈ nb b := by decide +kernel
  have h2 : ∃ j : Fin 3, ∀ a : Fin 14, (i, some (.inl a)) ∈ S → a.1 = j.1 := by
    by_cases h : ∃ a : Fin 14, (i, some (.inl a)) ∈ S
    · obtain ⟨a, ha⟩ := h
      obtain ⟨_, h, ha3⟩ := h1 _ ha
      cases h
      refine ⟨⟨a.1, ha3⟩, fun b hb ↦ ?_⟩
      obtain ⟨_, h, hb3⟩ := h1 _ hb
      cases h
      by_contra hab
      have hab' : a ≠ b := fun h ↦ hab (h ▸ rfl)
      have e1 : ¬ blk i (.inl a) (.inl b) := fun h ↦ hS ha hb (by simpa using hab') ⟨rfl, h⟩
      have e2 : ¬ blk i (.inl b) (.inl a) := fun h ↦ hS hb ha (by simpa using hab'.symm) ⟨rfl, h⟩
      have := htri a b ha3 hb3 hab'
      unfold blk at e1 e2
      split_ifs at e1 e2 <;> simp only [hAdj] at e1 e2 <;> tauto
    · exact ⟨0, fun a ha ↦ (h ⟨a, ha⟩).elim⟩
  obtain ⟨j, hj⟩ := h2
  obtain ⟨h3, h4⟩ := cc_bounds hm i
  obtain ⟨p, hn, hc, hl, hp⟩ := exists_long h3 h4 j
  obtain ⟨q, hqn, hqc, hql, hq⟩ : ∃ q : List (Fin 14 ⊕ Fin m), q.Nodup ∧ q.IsChain (blk i) ∧
      q.length = m + 12 ∧ ∀ a : Fin 14, .inl a ∈ q → a.1 ≠ j.1 := by
    cases hr : right i
    · exact ⟨p.reverse, by simpa using hn, by rw [List.isChain_reverse, blk_left hr]; exact hc,
        by simpa using hl, by simpa using hp⟩
    · exact ⟨p, hn, by rwa [blk_right hr], hl, hp⟩
  have hd : IsDipath (D m) (q.map fun y ↦ (i, some y)) := by
    refine ⟨?_, hqn.map fun a b h ↦ by simpa using h, ?_⟩
    · rintro h
      have := congrArg List.length h
      simp only [List.length_map, List.length_nil] at this
      omega
    · rw [List.isChain_map]; exact hqc.imp fun a b h ↦ ⟨rfl, h⟩
  obtain ⟨v, hv, hvS'⟩ := hM _ (isLongest hm hd (by simpa using hql))
  simp only [List.mem_map] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨a, rfl, -⟩ := h1 x hvS'
  exact hq a hx (hj a hvS')

/-! ### Transfer to `Fin (l * (l + 3))` -/

theorem isDipath_map (e : V ≃ W) (D : Digraph V) (E : Digraph W)
    (h : ∀ u v, E.Adj (e u) (e v) ↔ D.Adj u v) (p : List V) :
    IsDipath E (p.map e) ↔ IsDipath D p := by
  simp [IsDipath, List.isChain_map, h, List.nodup_map_iff e.injective]

theorem exists_counterexample (l : ℕ) (hl : 28 ≤ l) :
    ∃ D : Digraph (Fin (l * (l + 3))), (∀ u v, D.Adj u v → ¬ D.Adj v u) ∧
      pathOrder D Set.univ = l ∧ ¬ ∃ S, IsStable D S ∧ MeetsLongestDipaths D S := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 12 := ⟨l - 12, by omega⟩
  have hm : 16 ≤ m := by omega
  have e : Vert m ≃ Fin ((m + 12) * (m + 12 + 3)) := Fintype.equivFinOfCardEq (by
    simp only [Vert, Fintype.card_prod, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    ring)
  let E : Digraph (Fin ((m + 12) * (m + 12 + 3))) := ⟨fun u v ↦ (D m).Adj (e.symm u) (e.symm v)⟩
  have hE : ∀ u v, E.Adj (e u) (e v) ↔ (D m).Adj u v := fun u v ↦ by simp [E]
  have hle : ∀ q, IsDipath E q → q.length ≤ m + 12 := by
    intro q hq
    have h1 : IsDipath (D m) (q.map e.symm) := by
      rw [← isDipath_map e _ _ hE]; simpa using hq
    simpa using path_le hm _ h1.2.2 h1.2.1
  have hsp := (isDipath_map e _ _ hE _).2 (spine_path (m := m))
  refine ⟨E, fun u v ↦ D_oriented _ _, le_antisymm ?_ ?_, ?_⟩
  · apply csSup_le'
    rintro _ ⟨q, hq, -, rfl⟩
    exact hle q hq
  · refine le_csSup ⟨m + 12, ?_⟩ ⟨_, hsp, by simp, by simp⟩
    rintro _ ⟨q, hq, -, rfl⟩
    exact hle q hq
  · rintro ⟨S, hS, hM⟩
    refine no_stable hm ⟨e ⁻¹' S, fun u hu v hv huv h ↦
      hS hu hv (e.injective.ne huv) ((hE u v).2 h), fun p hp ↦ ?_⟩
    obtain ⟨v, hv, hvS⟩ := hM (p.map e) ⟨(isDipath_map e _ _ hE p).2 hp.1, fun q hq ↦ by
      have h1 : IsDipath (D m) (q.map e.symm) := by
        rw [← isDipath_map e _ _ hE]; simpa using hq
      simpa using hp.2 _ h1⟩
    simp only [List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, hu, hvS⟩

end LabordePayanXuong
