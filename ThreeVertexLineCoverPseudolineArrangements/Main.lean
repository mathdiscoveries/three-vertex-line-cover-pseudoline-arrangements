/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVertexLineCoverPseudolineArrangements.Grid
public import ThreeVertexLineCoverPseudolineArrangements.Upper

/-!
# The exact maximum

The three compared theorems. The upper bound is `upper_bound`, the extremal arrangements are those of
`exists_extremal`.
-/

public section

namespace ThreeVertexLineCoverPseudolineArrangements

/-- **Main theorem.** Let `K ≥ 2`. Consider all arrangements of at least three pseudolines, not all
through one point, with at most `K` vertices on every pseudoline, and all sets `S` of three distinct
vertices. The largest number of pseudolines through at least one point of `S` is `3` for `K = 2`,
`2K + 1` for even `K ≥ 4`, and `2K` for odd `K`. -/
theorem three_center_max (K : ℕ) (hK : 2 ≤ K) :
    IsGreatest {u : ℕ | ∃ (n : ℕ) (A : PseudolineArrangement n) (S : Finset RP2),
        3 ≤ n ∧ ¬ A.IsPencil ∧ (∀ i, A.vertsOn i ≤ K) ∧
          (S : Set RP2) ⊆ A.vertexSet ∧ S.card = 3 ∧ u = (A.linesMeeting S).ncard}
      (if K = 2 then 3 else if Even K then 2 * K + 1 else 2 * K) := by
  constructor
  · obtain ⟨n, A, S, -, h1, h2, h3, h4, h5, h6⟩ := exists_extremal K hK
    exact ⟨n, A, S, h1, h2, h3, h4, h5, h6⟩
  · rintro u ⟨n, A, S, hn, hA, hv, hS, hS3, rfl⟩
    exact upper_bound hn hA hv hS hS3

/-- The same maximum over arrangements of straight lines only: straight lines attain the maximum
over all pseudoline arrangements. -/
theorem three_center_max_straight (K : ℕ) (hK : 2 ≤ K) :
    IsGreatest {u : ℕ | ∃ (n : ℕ) (A : PseudolineArrangement n) (S : Finset RP2),
        (∀ i, ∃ W : Submodule ℝ E3, Module.finrank ℝ W = 2 ∧ A.curve i = projLine W) ∧
          3 ≤ n ∧ ¬ A.IsPencil ∧ (∀ i, A.vertsOn i ≤ K) ∧
            (S : Set RP2) ⊆ A.vertexSet ∧ S.card = 3 ∧ u = (A.linesMeeting S).ncard}
      (if K = 2 then 3 else if Even K then 2 * K + 1 else 2 * K) := by
  constructor
  · obtain ⟨n, A, S, h⟩ := exists_extremal K hK
    exact ⟨n, A, S, h⟩
  · rintro u ⟨n, A, S, -, hn, hA, hv, hS, hS3, rfl⟩
    exact upper_bound hn hA hv hS hS3

/-- When the pseudolines do not all pass through one point, every one of them contains at least two
vertices. This is why the main theorem starts at `K = 2`. -/
theorem two_le_vertsOn {n : ℕ} (A : PseudolineArrangement n) (hA : ¬ A.IsPencil) (i : Fin n) :
    2 ≤ A.vertsOn i :=
  two_le_vertsOn_aux hA i

end ThreeVertexLineCoverPseudolineArrangements
