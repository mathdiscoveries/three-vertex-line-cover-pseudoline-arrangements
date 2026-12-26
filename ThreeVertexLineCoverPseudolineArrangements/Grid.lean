/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVertexLineCoverPseudolineArrangements.Lines
public import ThreeVertexLineCoverPseudolineArrangements.Count
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Straight arrangements that attain the bound

For a set `U` of `K - 1` integers that contains `0` and a set `D` of signs with `D * U ⊆ U` and
`|D| + 2 ≤ K`, the lines `x = c z` and `y = c z` for `c ∈ U`, `y = d x` for `d ∈ D`, and `z = 0`
have at most `K` vertices on each line, and all of them pass through one of the three coordinate
points.
-/

public section

open Set

namespace ThreeVertexLineCoverPseudolineArrangements

/-- If every vertex on `i` lies on one of the members `f k` with `k ∈ J`, all different from `i`,
then `i` has at most `J.card` vertices. -/
theorem vertsOn_le {n : ℕ} {A : PseudolineArrangement n} {ι : Type*} {i : Fin n} (J : Finset ι)
    (f : ι → Fin n) (hf : ∀ k ∈ J, i ≠ f k)
    (h : ∀ p ∈ A.vertexSet, p ∈ A.curve i → ∃ k ∈ J, p ∈ A.curve (f k)) :
    A.vertsOn i ≤ J.card := by
  classical
  have ex : ∀ k, ∃ p, k ∈ J → p ∈ A.curve i ∧ p ∈ A.curve (f k) := by
    intro k
    by_cases hk : k ∈ J
    · obtain ⟨p, hp⟩ := PseudolineArrangement.exists_common (A := A) (hf k hk)
      exact ⟨p, fun _ => hp⟩
    · obtain ⟨γ, -, -, hγ⟩ := (A.isPseudoline i).1
      exact ⟨γ 1, fun h => absurd h hk⟩
  choose g hg using ex
  have hs : A.vertexSet ∩ A.curve i ⊆ (J.image g : Finset RP2) := by
    rintro p ⟨hp, hpi⟩
    obtain ⟨k, hk, hpk⟩ := h p hp hpi
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, hk, ?_⟩)
    exact PseudolineArrangement.eq_of_mem (hf k hk) (hg k hk).1 (hg k hk).2 hpi hpk
  calc A.vertsOn i ≤ ((J.image g : Finset RP2) : Set RP2).ncard :=
        Set.ncard_le_ncard hs (Finset.finite_toSet _)
    _ = (J.image g).card := Set.ncard_coe_finset _
    _ ≤ J.card := Finset.card_image_le

/-- A plane given by its equation. -/
theorem exists_plane (a b c : ℝ) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : ∃ W : Submodule ℝ E3,
    Module.finrank ℝ W = 2 ∧ ∀ x : E3, x ∈ W ↔ a * x 0 + b * x 1 + c * x 2 = 0 := by
  let m : E3 := !₂[a, b, c]
  have hm : m ≠ 0 := by
    intro h0
    refine h ⟨?_, ?_, ?_⟩
    · simpa [m] using congrArg (fun v : E3 => v 0) h0
    · simpa [m] using congrArg (fun v : E3 => v 1) h0
    · simpa [m] using congrArg (fun v : E3 => v 2) h0
  refine ⟨(ℝ ∙ m)ᗮ, ?_, fun x => ?_⟩
  · have h1 := (ℝ ∙ m).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hm] at h1
    have h2 : Module.finrank ℝ E3 = 3 := by simp
    omega
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [m, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The names of the lines. -/
private abbrev Idx (U D : Finset ℤ) := U ⊕ U ⊕ D ⊕ Unit

variable {U D : Finset ℤ}

/-- The linear form that vanishes on a line. -/
private def lin : Idx U D → E3 → ℝ
  | .inl c, x => x 0 - (c : ℤ) * x 2
  | .inr (.inl c), x => x 1 - (c : ℤ) * x 2
  | .inr (.inr (.inl d)), x => x 1 - (d : ℤ) * x 0
  | .inr (.inr (.inr _)), x => x 2

private theorem exists_plane_lin (k : Idx U D) : ∃ W : Submodule ℝ E3,
    Module.finrank ℝ W = 2 ∧ ∀ x : E3, x ∈ W ↔ lin k x = 0 := by
  rcases k with c | c | d | -
  · obtain ⟨W, hW, h⟩ := exists_plane 1 0 (-(c : ℤ)) (by simp)
    refine ⟨W, hW, fun x => (h x).trans ?_⟩
    simp [lin, sub_eq_add_neg]
  · obtain ⟨W, hW, h⟩ := exists_plane 0 1 (-(c : ℤ)) (by simp)
    refine ⟨W, hW, fun x => (h x).trans ?_⟩
    simp [lin, sub_eq_add_neg]
  · obtain ⟨W, hW, h⟩ := exists_plane (-(d : ℤ)) 1 0 (by simp)
    refine ⟨W, hW, fun x => (h x).trans ?_⟩
    simp [lin, sub_eq_add_neg, add_comm]
  · obtain ⟨W, hW, h⟩ := exists_plane 0 0 1 (by simp)
    refine ⟨W, hW, fun x => (h x).trans ?_⟩
    simp [lin]

private theorem lin_injective (hD : ∀ d ∈ D, d = 1 ∨ d = -1) {k k' : Idx U D}
    (h : ∀ x, lin k x = 0 → lin k' x = 0) : k = k' := by
  have hd : ∀ d : D, ((d : ℤ) : ℝ) ≠ 0 := by
    rintro ⟨d, hd⟩
    rcases hD d hd with rfl | rfl <;> norm_num
  rcases k with c | c | d | u <;> rcases k' with c' | c' | d' | u'
  · have := h !₂[(c : ℤ), 0, 1] (by simp [lin])
    have : (c : ℤ) = c' := by simpa [lin, sub_eq_zero] using this
    rw [Subtype.ext this]
  · have := h !₂[0, 1, 0] (by simp [lin])
    simp [lin] at this
  · have := h !₂[0, 1, 0] (by simp [lin])
    simp [lin] at this
  · have := h !₂[(c : ℤ), 0, 1] (by simp [lin])
    simp [lin] at this
  · have := h !₂[1, 0, 0] (by simp [lin])
    simp [lin] at this
  · have := h !₂[0, (c : ℤ), 1] (by simp [lin])
    have : (c : ℤ) = c' := by simpa [lin, sub_eq_zero] using this
    rw [Subtype.ext this]
  · have := h !₂[1, 0, 0] (by simp [lin])
    simp [lin, hd] at this
  · have := h !₂[0, (c : ℤ), 1] (by simp [lin])
    simp [lin] at this
  · have := h !₂[1, (d : ℤ), 0] (by simp [lin])
    simp [lin] at this
  · have := h !₂[1, (d : ℤ), 0] (by simp [lin])
    simp [lin] at this
    exact absurd this (by exact_mod_cast hd d)
  · have := h !₂[1, (d : ℤ), 0] (by simp [lin])
    have : (d : ℤ) = d' := by simpa [lin, sub_eq_zero] using this
    rw [Subtype.ext this]
  · have := h !₂[0, 0, 1] (by simp [lin])
    simp [lin] at this
  · have := h !₂[1, 0, 0] (by simp [lin])
    simp [lin] at this
  · have := h !₂[0, 1, 0] (by simp [lin])
    simp [lin] at this
  · have := h !₂[0, 1, 0] (by simp [lin])
    simp [lin] at this
  · rfl

/-- On every line there are at most `K` vertices: they lie on `K` other lines. -/
private theorem transversal {K : ℕ} (h0 : (0 : ℤ) ∈ U) (hU : U.card + 1 = K)
    (hD : ∀ d ∈ D, d = 1 ∨ d = -1) (hDU : ∀ d ∈ D, ∀ u ∈ U, d * u ∈ U) (hDK : D.card + 2 ≤ K)
    (k : Idx U D) : ∃ J : Finset (Idx U D), J.card ≤ K ∧ k ∉ J ∧
      ∀ x k', k' ≠ k → lin k x = 0 → lin k' x = 0 → ∃ j ∈ J, lin j x = 0 := by
  classical
  have hd : ∀ d : D, ((d : ℤ) : ℝ) * (d : ℤ) = 1 := by
    rintro ⟨d, hd⟩
    rcases hD d hd with rfl | rfl <;> norm_num
  have cU : ∀ f : U → Idx U D,
      (insert (.inr (.inr (.inr ()))) (Finset.univ.image f) : Finset (Idx U D)).card ≤ K := by
    intro f
    refine (Finset.card_insert_le _ _).trans ?_
    have : (Finset.univ.image f).card ≤ U.card := Finset.card_image_le.trans (by simp)
    omega
  rcases k with c | c | d | u
  · refine ⟨insert (.inr (.inr (.inr ()))) (Finset.univ.image fun u => .inr (.inl u)), cU _,
      by simp, fun x k' hk h h' => ?_⟩
    simp only [Finset.exists_mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and]
    rcases k' with c' | c' | d' | u'
    · left
      simp only [lin] at h h' ⊢
      have hne : ((c' : ℤ) : ℝ) - (c : ℤ) ≠ 0 := by
        rw [sub_ne_zero]
        intro e
        exact hk (by rw [Subtype.ext (Int.cast_injective e)])
      exact (mul_eq_zero.1 (by linear_combination h - h' :
        (((c' : ℤ) : ℝ) - (c : ℤ)) * x 2 = 0)).resolve_left hne
    · exact Or.inr ⟨c', h'⟩
    · refine Or.inr ⟨⟨d' * c, hDU _ d'.2 _ c.2⟩, ?_⟩
      simp only [lin] at h h' ⊢
      push_cast
      linear_combination h' + (d' : ℤ) * h
    · exact Or.inl h'
  · refine ⟨insert (.inr (.inr (.inr ()))) (Finset.univ.image fun u => .inl u), cU _,
      by simp, fun x k' hk h h' => ?_⟩
    simp only [Finset.exists_mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and]
    rcases k' with c' | c' | d' | u'
    · exact Or.inr ⟨c', h'⟩
    · left
      simp only [lin] at h h' ⊢
      have hne : ((c' : ℤ) : ℝ) - (c : ℤ) ≠ 0 := by
        rw [sub_ne_zero]
        intro e
        exact hk (by rw [Subtype.ext (Int.cast_injective e)])
      exact (mul_eq_zero.1 (by linear_combination h - h' :
        (((c' : ℤ) : ℝ) - (c : ℤ)) * x 2 = 0)).resolve_left hne
    · refine Or.inr ⟨⟨d' * c, hDU _ d'.2 _ c.2⟩, ?_⟩
      simp only [lin] at h h' ⊢
      push_cast
      linear_combination (d' : ℤ) * h - (d' : ℤ) * h' - x 0 * hd d'
    · exact Or.inl h'
  · refine ⟨insert (.inr (.inr (.inr ()))) (Finset.univ.image fun u => .inl u), cU _,
      by simp, fun x k' hk h h' => ?_⟩
    simp only [Finset.exists_mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and]
    rcases k' with c' | c' | d' | u'
    · exact Or.inr ⟨c', h'⟩
    · refine Or.inr ⟨⟨d * c', hDU _ d.2 _ c'.2⟩, ?_⟩
      simp only [lin] at h h' ⊢
      push_cast
      linear_combination (d : ℤ) * h' - (d : ℤ) * h - x 0 * hd d
    · refine Or.inr ⟨⟨0, h0⟩, ?_⟩
      simp only [lin] at h h' ⊢
      have hne : ((d' : ℤ) : ℝ) - (d : ℤ) ≠ 0 := by
        rw [sub_ne_zero]
        intro e
        exact hk (by rw [Subtype.ext (Int.cast_injective e)])
      have := (mul_eq_zero.1 (by linear_combination h - h' :
        (((d' : ℤ) : ℝ) - (d : ℤ)) * x 0 = 0)).resolve_left hne
      rw [this]
      simp
    · exact Or.inl h'
  · refine ⟨insert (.inl ⟨0, h0⟩) (insert (.inr (.inl ⟨0, h0⟩))
      (Finset.univ.image fun d => .inr (.inr (.inl d)))), ?_, by simp, fun x k' hk h h' => ?_⟩
    · refine (Finset.card_insert_le _ _).trans ?_
      have h1 := Finset.card_insert_le (.inr (.inl ⟨0, h0⟩) : Idx U D)
        (Finset.univ.image fun d => .inr (.inr (.inl d)))
      have h2 : (Finset.univ.image fun d : D => (.inr (.inr (.inl d)) : Idx U D)).card ≤ D.card :=
        Finset.card_image_le.trans (by simp)
      omega
    simp only [Finset.exists_mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and]
    rcases k' with c' | c' | d' | u'
    · left
      simp only [lin] at h h' ⊢
      push_cast
      linear_combination h' + (c' : ℤ) * h
    · right; left
      simp only [lin] at h h' ⊢
      push_cast
      linear_combination h' + (c' : ℤ) * h
    · exact Or.inr (Or.inr ⟨d', h'⟩)
    · exact absurd rfl hk

/-- The straight arrangement of the given parameters. -/
theorem exists_grid {K : ℕ} (U D : Finset ℤ) (h0 : (0 : ℤ) ∈ U) (hU : U.card + 1 = K)
    (hD : ∀ d ∈ D, d = 1 ∨ d = -1) (hDU : ∀ d ∈ D, ∀ u ∈ U, d * u ∈ U) (hDK : D.card + 2 ≤ K) :
    ∃ (n : ℕ) (A : PseudolineArrangement n) (S : Finset RP2),
      (∀ i, ∃ W : Submodule ℝ E3, Module.finrank ℝ W = 2 ∧ A.curve i = projLine W) ∧
        3 ≤ n ∧ ¬ A.IsPencil ∧ (∀ i, A.vertsOn i ≤ K) ∧
          (S : Set RP2) ⊆ A.vertexSet ∧ S.card = 3 ∧
            2 * U.card + D.card + 1 = (A.linesMeeting S).ncard := by
  classical
  let I := Idx U D
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hcard : Fintype.card I = 2 * U.card + D.card + 1 := by
    simp only [I, Idx, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
    omega
  choose W hW hWl using fun k : I => exists_plane_lin k
  obtain ⟨A, hAc⟩ := exists_line_arrangement (Fintype.card I) (fun i => W (e i)) (fun i => hW _) (by
    intro i j h
    refine e.injective (lin_injective hD fun x hx => ?_)
    have h : W (e i) = W (e j) := h
    exact (hWl _ x).1 (h ▸ (hWl _ x).2 hx))
  have mem : ∀ (k : I) (x : S2), toRP2 x ∈ A.curve (e.symm k) ↔ lin k (x : E3) = 0 := by
    intro k x
    rw [hAc, toRP2_mem_projLine, Equiv.apply_symm_apply, hWl]
  let x₀ : I := .inl ⟨0, h0⟩
  let y₀ : I := .inr (.inl ⟨0, h0⟩)
  let z₀ : I := .inr (.inr (.inr ()))
  let E : Fin 3 → S2 := fun k => ⟨EuclideanSpace.single k 1, by simp⟩
  have hE : ∀ k i : Fin 3, (E k : E3) i = if i = k then 1 else 0 := by
    intro k i
    simp [E]
  have hEne : ∀ k k' : Fin 3, k ≠ k' → toRP2 (E k) ≠ toRP2 (E k') := by
    intro k k' hk h
    have h1 : (E k : E3) k = 1 := by simp [hE]
    have h2 : (E k' : E3) k = 0 := by simp [hE, hk]
    rcases toRP2_eq_iff.1 h with h | h
    · rw [h, h2] at h1
      norm_num at h1
    · rw [h] at h1
      simp [h2] at h1
  have hv : ∀ (k k' : I) (x : S2), k ≠ k' → lin k (x : E3) = 0 → lin k' (x : E3) = 0 →
      toRP2 x ∈ A.vertexSet := fun k k' x hk h h' =>
    ⟨e.symm k, e.symm k', e.symm.injective.ne hk, (mem _ _).2 h, (mem _ _).2 h'⟩
  refine ⟨_, A, {toRP2 (E 2), toRP2 (E 0), toRP2 (E 1)}, fun i => ⟨_, hW _, hAc i⟩, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have : 0 < U.card := Finset.card_pos.2 ⟨0, h0⟩
    omega
  · rintro ⟨p, hp⟩
    obtain ⟨x, rfl⟩ := toRP2_surjective p
    have h1 := (mem x₀ x).1 (hp _)
    have h2 := (mem y₀ x).1 (hp _)
    have h3 := (mem z₀ x).1 (hp _)
    simp only [x₀, y₀, z₀, lin] at h1 h2 h3
    rw [h3, mul_zero, sub_zero] at h1 h2
    have hx : (x : E3) = 0 := by
      ext i
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
    have := norm_S2 x
    rw [hx, norm_zero] at this
    norm_num at this
  · intro i
    obtain ⟨J, hJ, hiJ, h⟩ := transversal h0 hU hD hDU hDK (e i)
    refine (vertsOn_le J e.symm (fun k hk hik => ?_) fun p hp hpi => ?_).trans hJ
    · exact hiJ (by rw [hik, Equiv.apply_symm_apply]; exact hk)
    · obtain ⟨x, rfl⟩ := toRP2_surjective p
      obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ toRP2 x ∈ A.curve j := by
        obtain ⟨j, j', hjj, h1, h2⟩ := hp
        by_cases hj : j = i
        · exact ⟨j', fun h' => hjj (hj.trans h'.symm), h2⟩
        · exact ⟨j, hj, h1⟩
      have mem' : ∀ j, toRP2 x ∈ A.curve j ↔ lin (e j) (x : E3) = 0 := by
        intro j
        rw [← mem, Equiv.symm_apply_apply]
      obtain ⟨k, hk, hk'⟩ := h x (e j) (e.injective.ne hji) ((mem' i).1 hpi) ((mem' j).1 hj)
      exact ⟨k, hk, (mem _ _).2 hk'⟩
  · intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact hv x₀ y₀ _ (by simp [x₀, y₀]) (by simp [x₀, lin, hE]) (by simp [y₀, lin, hE])
    · exact hv z₀ y₀ _ (fun h => by injection h with h; injection h) (by simp [z₀, lin, hE]) (by simp [y₀, lin, hE])
    · exact hv z₀ x₀ _ (by simp [z₀, x₀]) (by simp [z₀, lin, hE]) (by simp [x₀, lin, hE])
  · exact Finset.card_eq_three.2 ⟨_, _, _, hEne 2 0 (by decide), hEne 2 1 (by decide),
      hEne 0 1 (by decide), rfl⟩
  · have huniv : A.linesMeeting {toRP2 (E 2), toRP2 (E 0), toRP2 (E 1)} = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro i
      obtain ⟨k, rfl⟩ := e.symm.surjective i
      rcases k with c | c | d | u
      · exact ⟨toRP2 (E 1), by simp, (mem _ _).2 (by simp [lin, hE])⟩
      · exact ⟨toRP2 (E 0), by simp, (mem _ _).2 (by simp [lin, hE])⟩
      · exact ⟨toRP2 (E 2), by simp, (mem _ _).2 (by simp [lin, hE])⟩
      · exact ⟨toRP2 (E 0), by simp, (mem _ _).2 (by simp [lin, hE])⟩
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, hcard]

/-- For every `K` with `2 ≤ K` straight lines attain the bound. -/
theorem exists_extremal (K : ℕ) (hK : 2 ≤ K) :
    ∃ (n : ℕ) (A : PseudolineArrangement n) (S : Finset RP2),
      (∀ i, ∃ W : Submodule ℝ E3, Module.finrank ℝ W = 2 ∧ A.curve i = projLine W) ∧
        3 ≤ n ∧ ¬ A.IsPencil ∧ (∀ i, A.vertsOn i ≤ K) ∧
          (S : Set RP2) ⊆ A.vertexSet ∧ S.card = 3 ∧
            (if K = 2 then 3 else if Even K then 2 * K + 1 else 2 * K) =
              (A.linesMeeting S).ncard := by
  split_ifs with h2 he
  · subst h2
    simpa using exists_grid (K := 2) {0} ∅ (by simp) (by simp) (by simp) (by simp) (by simp)
  · obtain ⟨m, rfl⟩ : ∃ m, K = 2 * m + 2 := by
      obtain ⟨m, hm⟩ := he
      exact ⟨m - 1, by omega⟩
    have hc : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
      rw [Int.card_Icc]
      omega
    have hD : ({1, -1} : Finset ℤ).card = 2 := by decide
    have h := exists_grid (K := 2 * m + 2) (Finset.Icc (-(m : ℤ)) m) {1, -1}
      (by simp) (by omega) (by simp) (by
        intro d hd u hu
        rw [Finset.mem_Icc] at hu ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;> constructor <;> omega) (by omega)
    rw [hc, hD] at h
    have e : 2 * (2 * m + 1) + 2 + 1 = 2 * (2 * m + 2) + 1 := by ring
    rwa [e] at h
  · have h3 : 3 ≤ K := by omega
    have hc : (Finset.Icc (0 : ℤ) ((K : ℤ) - 2)).card = K - 1 := by
      rw [Int.card_Icc]
      omega
    have h := exists_grid (K := K) (Finset.Icc (0 : ℤ) ((K : ℤ) - 2)) {1}
      (by rw [Finset.mem_Icc]; omega) (by omega) (by simp) (fun d hd u hu => by
        rwa [Finset.mem_singleton.1 hd, one_mul]) (by simp; omega)
    rw [hc, Finset.card_singleton] at h
    have e : 2 * (K - 1) + 1 + 1 = 2 * K := by omega
    rwa [e] at h

end ThreeVertexLineCoverPseudolineArrangements
