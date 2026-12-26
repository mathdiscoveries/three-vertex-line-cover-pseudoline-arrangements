/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVertexLineCoverPseudolineArrangements.Sanity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of the definitions that only the proofs use

`Sanity.lean` tests the definitions of the compared statements. This file gives a test that holds
and a test that fails for each public definition that occurs only in the proofs or in the tests. Most
of them use the triangle of the three coordinate lines. The rankings are tested on seven lines.
-/

public section

namespace ThreeVertexLineCoverPseudolineArrangements.HelperTests

/-! ## The sphere -/

private theorem bc (k i : Fin 3) : (basisPt k : E3) i = if i = k then 1 else 0 := by
  simp [basisPt]

theorem basisPt_holds : (basisPt 0 : E3) 0 = 1 := by simp [bc]

theorem basisPt_fails : (basisPt 0 : E3) 1 ≠ 1 := by simp [bc]

theorem signAction_holds (x : S2) : (letI := signAction; (-1 : ℤˣ) • x) = -x :=
  Subtype.ext (by
    change (((-1 : ℤˣ) : ℤ) : ℝ) • (x : E3) = -(x : E3)
    simp)

theorem signAction_fails (x : S2) : (letI := signAction; (-1 : ℤˣ) • x) ≠ x := by
  rw [signAction_holds]
  exact (S2_ne_neg x).symm

theorem dir_holds (h : (2 : ℝ) • (basisPt 0 : E3) ≠ 0) : dir _ h = basisPt 0 := by
  refine Subtype.ext ?_
  rw [dir_coe, norm_smul, norm_S2, smul_smul]
  norm_num

theorem dir_fails (h : -(basisPt 0 : E3) ≠ 0) : dir _ h ≠ basisPt 0 := by
  intro e
  have h1 := congrArg (fun x : S2 => (x : E3) 0) e
  simp only [dir_coe, norm_neg, norm_S2] at h1
  norm_num [bc] at h1

/-- A coordinate line has a lift. -/
theorem isLift_holds : ∃ Γ, IsLift (toRP2 '' {x : S2 | (x : E3) 0 = 0}) Γ :=
  coordinate_line_isSimpleClosedCurve.exists_lift

/-- A constant path is not a lift. -/
theorem isLift_fails (L : Set RP2) (x : S2) : ¬ IsLift L fun _ => x := by
  intro h
  obtain ⟨m, hm⟩ := h.inj 0 (1 / 2) rfl
  have h1 : (2 * m + 1 : ℝ) = 0 := by linarith
  have h2 : 2 * m + 1 = 0 := by exact_mod_cast h1
  omega

theorem offCone_holds : (basisPt 1 : E3) ∈ OffCone fun _ => (basisPt 0 : E3) := by
  refine ⟨fun h => ?_, fun _ c _ h => ?_⟩
  · have h1 := congrArg (fun v : E3 => v 1) h
    simp [bc] at h1
  · have h1 := congrArg (fun v : E3 => v 1) h
    simp [bc] at h1

theorem offCone_fails : ¬ (2 : ℝ) • (basisPt 0 : E3) ∈ OffCone fun _ => (basisPt 0 : E3) :=
  fun h => h.2 0 2 two_pos rfl

theorem horiz_holds (b : OrthonormalBasis (Fin 3) ℝ E3) : horiz b (b 0) = 1 := by
  simp [horiz, b.inner_eq_zero (show (1 : Fin 3) ≠ 0 by decide)]

theorem horiz_fails (b : OrthonormalBasis (Fin 3) ℝ E3) : horiz b (b 2) ≠ 1 := by
  rw [horiz_two]
  exact zero_ne_one

theorem windFn_holds (b : OrthonormalBasis (Fin 3) ℝ E3) : windFn b (b 2) (-b 2) (b 2) = 8 := by
  rw [windFn_low, b.orthonormal.1 2, b.inner_eq_one]
  norm_num

theorem windFn_fails (b : OrthonormalBasis (Fin 3) ℝ E3) : windFn b (b 0) (b 2) (b 0) ≠ 0 := by
  rw [windFn_up, horiz_holds]
  simp

/-! ## Members through given points -/

section Triangle

variable (A : PseudolineArrangement 3)
  (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0})
include hA

private theorem mem_tri (x : S2) (i : Fin 3) : toRP2 x ∈ A.curve i ↔ (x : E3) i = 0 := by
  rw [hA]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases toRP2_eq_iff.1 hxy with rfl | rfl
    · exact hy
    · have h : -(x : E3) i = 0 := hy
      exact neg_eq_zero.1 h
  · exact fun h => ⟨x, h, rfl⟩

private theorem mem_corner (k i : Fin 3) : toRP2 (basisPt k) ∈ A.curve i ↔ i ≠ k := by
  rw [mem_tri A hA, bc]
  simp

theorem only_holds : Only A (basisPt 1) (basisPt 0) (basisPt 0) 0 :=
  ⟨(mem_corner A hA _ _).2 (by decide), fun h => (mem_corner A hA _ _).1 h rfl,
    fun h => (mem_corner A hA _ _).1 h rfl⟩

/-- Every line through a corner of the triangle passes through a second corner. -/
theorem only_fails (i : Fin 3) : ¬ Only A (basisPt 0) (basisPt 1) (basisPt 2) i := by
  intro h
  have h1 := (mem_corner A hA _ _).1 h.on
  have h2 := h.off
  have h3 := h.off'
  rw [mem_corner A hA, not_not] at h2 h3
  exact absurd (h2.symm.trans h3) (by decide)

theorem conc_holds : Conc A 0 0 1 :=
  ⟨toRP2 (basisPt 2), (mem_corner A hA _ _).2 (by decide), (mem_corner A hA _ _).2 (by decide),
    (mem_corner A hA _ _).2 (by decide)⟩

theorem conc_fails : ¬ Conc A 0 1 2 := by
  rintro ⟨q, h0, h1, h2⟩
  refine triangle_not_isPencil A hA ⟨q, fun i => ?_⟩
  fin_cases i
  exacts [h0, h1, h2]

theorem cl_holds : 0 ∈ cl A (basisPt 1) (basisPt 0) (basisPt 0) := mem_cl.2 (only_holds A hA)

theorem cl_fails (i : Fin 3) : ¬ i ∈ cl A (basisPt 0) (basisPt 1) (basisPt 2) :=
  fun h => only_fails A hA i (mem_cl.1 h)

theorem both_holds : 0 ∈ both A (basisPt 0) (basisPt 1) (basisPt 2) :=
  mem_both.2 ⟨(mem_corner A hA _ _).2 (by decide), (mem_corner A hA _ _).2 (by decide),
    fun h => (mem_corner A hA _ _).1 h rfl⟩

theorem both_fails : ¬ 1 ∈ both A (basisPt 0) (basisPt 1) (basisPt 2) :=
  fun h => (mem_corner A hA _ _).1 (mem_both.1 h).1 rfl

theorem through_holds : 0 ∈ through A (basisPt 1) (basisPt 2) (basisPt 2) := by
  simp [through, mem_corner A hA]

theorem through_fails (i : Fin 3) : ¬ i ∈ through A (basisPt 0) (basisPt 1) (basisPt 2) := by
  simp only [through, Finset.mem_filter, mem_corner A hA]
  revert i
  decide

/-! ## Sides, signs and frames -/

omit hA in
theorem sides_holds : Nonempty (Sides A) := A.exists_sides (by decide)

omit hA in
/-- A side function is odd, so it is not constant and positive. -/
theorem sides_fails (i : Fin 3) : ¬ ∃ S : Sides A, S.s i = fun _ => 1 := by
  rintro ⟨S, h⟩
  have h1 := S.neg i (basisPt 0)
  rw [h] at h1
  norm_num at h1

theorem sg_holds (S : Sides A) : S.sg (basisPt 0) (basisPt 0) 0 = 1 :=
  S.sq 0 _ fun h => (mem_corner A hA _ _).1 h rfl

theorem sg_fails (S : Sides A) : S.sg (basisPt 0) (-basisPt 0) 0 ≠ 1 := by
  have h1 : S.s 0 (basisPt 0) * S.s 0 (basisPt 0) = 1 := sg_holds A hA S
  intro h
  rw [Sides.sg, S.neg, mul_neg, h1] at h
  norm_num at h

theorem cs_holds (S : Sides A) : 0 ∈ cs S (basisPt 1) (basisPt 0) (basisPt 0) 1 :=
  mem_cs.2 ⟨only_holds A hA, sg_holds A hA S⟩

theorem cs_fails (S : Sides A) : ¬ 0 ∈ cs S (basisPt 1) (basisPt 0) (basisPt 0) (-1) := by
  intro h
  have h1 := (mem_cs.1 h).2
  rw [sg_holds A hA S] at h1
  norm_num at h1

/-- Each line `i` of the triangle passes through the corner `i + 1`. -/
theorem frame_holds (S : Sides A) : Nonempty (Frame S fun i => basisPt (i + 1)) :=
  exists_frame S (by decide) _ fun i => (mem_corner A hA _ _).2 (by revert i; decide)

/-- The common point of the lines `0` and `1` is not the corner at which the line `0` starts. -/
theorem frame_fails (S : Sides A) :
    ¬ ∃ F : Frame S fun i => basisPt (i + 1), F.p 0 1 = basisPt 1 := by
  rintro ⟨F, h⟩
  have h1 : ¬ toRP2 (basisPt 1) ∈ A.curve 1 := fun h => (mem_corner A hA _ _).1 h rfl
  have h2 := F.right 0 1 h1
  rw [h] at h2
  exact h1 h2

theorem centred_holds (S : Sides A) (F : Frame S fun i => basisPt (i + 1)) :
    Centred F (basisPt 1) (basisPt 0) (basisPt 0) where
  hn := by decide
  hA := triangle_not_isPencil A hA
  xa a h := by
    have h1 := h.off
    rw [mem_corner A hA, not_not] at h1
    subst h1
    rfl
  xb _ h := absurd h.on h.off
  xc _ h := absurd h.on h.off'

theorem centred_fails (S : Sides A) (F : Frame S fun i => basisPt (i + 1)) :
    ¬ Centred F (basisPt 2) (basisPt 0) (basisPt 0) := by
  intro C
  have h0 : ¬ toRP2 (basisPt 0) ∈ A.curve 0 := fun h => (mem_corner A hA _ _).1 h rfl
  have h1 : basisPt (0 + 1) = basisPt 2 := C.xa 0 ⟨(mem_corner A hA _ _).2 (by decide), h0, h0⟩
  exact absurd (toRP2_basisPt_injective (congrArg toRP2 h1)) (by decide)

omit hA in
theorem e_holds (S : Sides A) (F : Frame S fun i => basisPt (i + 1)) : F.e 0 0 = 1 := by
  simp [Frame.e]

omit hA in
theorem e_fails (S : Sides A) (F : Frame S fun i => basisPt (i + 1)) : F.e 0 1 ≠ 0 := by
  intro h
  have h1 := F.e_sq 0 1
  rw [h] at h1
  norm_num at h1

end Triangle

/-! ## Counting -/

private theorem exists_pt (u v w : ℝ) (h : ¬ (u = 0 ∧ v = 0 ∧ w = 0)) : ∃ (c : ℝ) (x : S2),
    c ≠ 0 ∧ (x : E3) 0 = c * u ∧ (x : E3) 1 = c * v ∧ (x : E3) 2 = c * w := by
  have hm : (!₂[u, v, w] : E3) ≠ 0 := by
    intro h0
    refine h ⟨?_, ?_, ?_⟩
    · simpa using congrArg (fun v : E3 => v 0) h0
    · simpa using congrArg (fun v : E3 => v 1) h0
    · simpa using congrArg (fun v : E3 => v 2) h0
  refine ⟨‖(!₂[u, v, w] : E3)‖⁻¹, dir _ hm, inv_ne_zero (norm_ne_zero_iff.2 hm), ?_, ?_, ?_⟩ <;>
    simp [dir_coe]

/-- The points used in the next tests exist. -/
theorem exists_off_point : ∃ u : S2, (u : E3) 0 ≠ 0 ∧ (u : E3) 1 ≠ 0 := by
  obtain ⟨c, x, hc, h0, h1, -⟩ := exists_pt 1 1 0 (by simp)
  exact ⟨x, by simpa [h0] using hc, by simpa [h1] using hc⟩

theorem corners_holds : toRP2 (basisPt 0) ∈ corners :=
  Finset.mem_map.2 ⟨0, Finset.mem_univ _, rfl⟩

theorem corners_fails (u : S2) (h0 : (u : E3) 0 ≠ 0) (h1 : (u : E3) 1 ≠ 0) :
    ¬ toRP2 u ∈ corners := by
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_map.1 h
  have hk' : toRP2 (basisPt k) = toRP2 u := hk
  have h2 : (0 : Fin 3) = k ∧ (1 : Fin 3) = k := by
    rcases toRP2_eq_iff.1 hk'.symm with rfl | rfl
    · simpa [bc] using And.intro h0 h1
    · simpa [bc] using And.intro h0 h1
  exact absurd (h2.1.trans h2.2.symm) (by decide)

section Count

variable (A : PseudolineArrangement 3)
  (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) (S : Sides A) (u : S2)
  (h0 : (u : E3) 0 ≠ 0) (h1 : (u : E3) 1 ≠ 0)
include hA h0 h1

omit h1 in
private theorem only_zero : Only A (basisPt 1) (basisPt 0) u 0 :=
  ⟨(mem_corner A hA _ _).2 (by decide), fun h => (mem_corner A hA _ _).1 h rfl,
    fun h => h0 ((mem_tri A hA _ _).1 h)⟩

omit h0 in
private theorem only_one : Only A (basisPt 0) u (basisPt 1) 1 :=
  ⟨(mem_corner A hA _ _).2 (by decide), fun h => h1 ((mem_tri A hA _ _).1 h),
    fun h => (mem_corner A hA _ _).1 h rfl⟩

omit h0 h1 in
private theorem eq_zero {b : Fin 3} (h : Only A (basisPt 1) (basisPt 0) u b) : b = 0 := by
  have h2 := h.off
  rwa [mem_corner A hA, not_not] at h2

/-- The line `0` is the only member of the class of the corner `1`, and the line `1` of the class of
the corner `0` meets it. -/
theorem tn_holds :
    tn S u (basisPt 1) (basisPt 0) 0 (S.sg (basisPt 0) u 0) = 1 := by
  classical
  rw [tn, Finset.card_eq_one]
  refine ⟨0, Finset.ext fun b => ?_⟩
  rw [Finset.mem_filter, mem_cs, Finset.mem_singleton]
  constructor
  · exact fun h => eq_zero A hA u h.1.1
  · rintro rfl
    exact ⟨⟨only_zero A hA u h0, rfl⟩, 1, only_one A hA u h1, conc_holds A hA⟩

omit h1 in
/-- No member of that class has the opposite sign. -/
theorem tn_fails :
    tn S u (basisPt 1) (basisPt 0) 0 (-S.sg (basisPt 0) u 0) ≠ 1 := by
  classical
  intro h
  rw [tn, Finset.card_eq_one] at h
  obtain ⟨b, hb⟩ := h
  have h2 := Finset.ext_iff.1 hb b
  rw [Finset.mem_filter, mem_cs, Finset.mem_singleton] at h2
  obtain ⟨⟨h3, h4⟩, -⟩ := h2.2 rfl
  rw [eq_zero A hA u h3] at h4
  have h5 := S.sg_sq (only_zero A hA u h0)
  have h6 : S.sg (basisPt 0) u 0 = 0 := by linarith
  rw [h6] at h5
  norm_num at h5

end Count

theorem sgn_holds : sgn true = 1 := rfl

theorem sgn_fails : sgn false ≠ 1 := by norm_num [sgn]

/-! ## Rankings -/

/-- Three lines through `P`, three lines through `Q` and one line `c` through `R`. The `k`-th line
through `P` and the `l`-th line through `Q` meet on `c` exactly when `k = l`. -/
private theorem exists_seven : ∃ (A : PseudolineArrangement 7) (a b : Fin 3 → Fin 7) (c : Fin 7)
    (P Q R : S2), (∀ k, Only A P Q R (a k)) ∧ (∀ k, Only A Q R P (b k)) ∧ Only A R P Q c ∧
      ∀ k l, Conc A (a k) (b l) c ↔ k = l := by
  let n0 : Fin 7 → ℝ := ![0, 1, 2, 0, 1, 2, 0]
  let n1 : Fin 7 → ℝ := ![-1, -1, -1, -1, -1, -1, 0]
  let n2 : Fin 7 → ℝ := ![0, 0, 0, 1, 1, 1, 1]
  have hp : ∀ i, ∃ W : Submodule ℝ E3, Module.finrank ℝ W = 2 ∧
      ∀ x : E3, x ∈ W ↔ n0 i * x 0 + n1 i * x 1 + n2 i * x 2 = 0 := fun i =>
    exists_plane _ _ _ (by fin_cases i <;> simp [n0, n1, n2])
  choose W hW hWl using hp
  obtain ⟨A, hA⟩ := exists_line_arrangement 7 W hW (fun i j h => by
    have key : ∀ u v w : ℝ, n0 i * u + n1 i * v + n2 i * w = 0 ↔
        n0 j * u + n1 j * v + n2 j * w = 0 := fun u v w => by
      have h1 := hWl i !₂[u, v, w]
      have h2 := hWl j !₂[u, v, w]
      rw [h] at h1
      simpa using h1.symm.trans h2
    have h1 := key 0 0 1
    have h2 := key 1 0 0
    have h3 := key 1 1 0
    have h4 := key 1 2 0
    clear key h hWl hW
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso; revert h1 h2 h3 h4; norm_num [n0, n1, n2]))
  have mem : ∀ i (x : S2), toRP2 x ∈ A.curve i ↔
      n0 i * (x : E3) 0 + n1 i * (x : E3) 1 + n2 i * (x : E3) 2 = 0 := fun i x => by
    rw [hA, toRP2_mem_projLine, hWl]
  let a : Fin 3 → Fin 7 := ![0, 1, 2]
  let b : Fin 3 → Fin 7 := ![3, 4, 5]
  have ca : ∀ k, n0 (a k) = ((k : ℕ) : ℝ) ∧ n1 (a k) = -1 ∧ n2 (a k) = 0 := fun k => by
    fin_cases k <;> simp [n0, n1, n2, a]
  have cb : ∀ k, n0 (b k) = ((k : ℕ) : ℝ) ∧ n1 (b k) = -1 ∧ n2 (b k) = 1 := fun k => by
    fin_cases k <;> simp [n0, n1, n2, b]
  have cc : n0 6 = 0 ∧ n1 6 = 0 ∧ n2 6 = 1 := by simp [n0, n1, n2]
  have ma : ∀ k (x : S2), toRP2 x ∈ A.curve (a k) ↔ (x : E3) 1 = ((k : ℕ) : ℝ) * (x : E3) 0 := by
    intro k x
    rw [mem, (ca k).1, (ca k).2.1, (ca k).2.2]
    constructor <;> intro h <;> linarith
  have mb : ∀ k (x : S2), toRP2 x ∈ A.curve (b k) ↔
      (x : E3) 1 = ((k : ℕ) : ℝ) * (x : E3) 0 + (x : E3) 2 := by
    intro k x
    rw [mem, (cb k).1, (cb k).2.1, (cb k).2.2]
    constructor <;> intro h <;> linarith
  have mc : ∀ x : S2, toRP2 x ∈ A.curve 6 ↔ (x : E3) 2 = 0 := by
    intro x
    rw [mem, cc.1, cc.2.1, cc.2.2]
    constructor <;> intro h <;> linarith
  obtain ⟨t, Q, ht, q0, q1, q2⟩ := exists_pt 0 1 1 (by simp)
  refine ⟨A, a, b, 6, basisPt 2, Q, basisPt 1, fun k => ⟨?_, ?_, ?_⟩, fun k => ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, fun k l => ⟨?_, ?_⟩⟩
  · simp [ma, bc]
  · simpa [ma, q0, q1] using ht
  · simp [ma, bc]
  · simp [mb, q0, q1, q2]
  · simp [mb, bc]
  · simp [mb, bc]
  · simp [mc, bc]
  · simp [mc, bc]
  · simpa [mc, q2] using ht
  · rintro ⟨q, h1, h2, h3⟩
    obtain ⟨x, rfl⟩ := toRP2_surjective q
    rw [ma] at h1
    rw [mb] at h2
    rw [mc] at h3
    have h4 : (((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (x : E3) 0 = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : ((k : ℕ) : ℝ) = ((l : ℕ) : ℝ) := by linarith
      exact Fin.ext (by exact_mod_cast h6)
    · refine absurd ⟨x, ?_⟩ zero_not_S2
      ext i
      fin_cases i
      · exact h5
      · change (x : E3) 1 = 0
        rw [h1, h5, mul_zero]
      · exact h3
  · rintro rfl
    obtain ⟨s, x, -, x0, x1, x2⟩ := exists_pt 1 ((k : ℕ) : ℝ) 0 (by simp)
    refine ⟨toRP2 x, (ma k x).2 ?_, (mb k x).2 ?_, (mc x).2 ?_⟩
    · rw [x0, x1]; ring
    · rw [x0, x1, x2]; ring
    · rw [x2, mul_zero]

/-- There are rankings with the property, for three classes that contain concurrent members. -/
theorem rankProp_holds : ∃ (n : ℕ) (A : PseudolineArrangement n) (S : Sides A) (P Q R : S2)
    (a b c : Fin n) (r r' : Fin n → ℝ), Only A P Q R a ∧ Only A Q R P b ∧ Only A R P Q c ∧
      Conc A a b c ∧ RankProp S P Q R r r' := by
  obtain ⟨A, a, b, c, P, Q, R, ha, hb, hc, h⟩ := exists_seven
  obtain ⟨S⟩ := A.exists_sides (by decide)
  have hab : a 0 ≠ a 1 := by
    intro e
    have h1 := (h 0 0).2 rfl
    rw [e] at h1
    exact absurd ((h 1 0).1 h1) (by decide)
  have hA : ¬ A.IsPencil := by
    rintro ⟨p, hp⟩
    have h1 := PseudolineArrangement.eq_of_mem hab (hp _) (hp _) (ha 0).on (ha 1).on
    exact hc.off (h1 ▸ hp c)
  obtain ⟨r, r', -, h1, -, -⟩ := exists_ranks S (by decide) hA (ha 0) (hb 0) hc
  exact ⟨7, A, S, P, Q, R, a 0, b 0, c, r, r', ha 0, hb 0, hc, (h 0 0).2 rfl, h1⟩

/-- Constant rankings do not always have the property. -/
theorem rankProp_fails : ¬ ∀ (n : ℕ) (A : PseudolineArrangement n) (S : Sides A) (P Q R : S2),
    RankProp S P Q R (fun _ => 0) (fun _ => 0) := by
  intro H
  obtain ⟨A, a, b, c, P, Q, R, ha, hb, hc, h⟩ := exists_seven
  obtain ⟨S⟩ := A.exists_sides (by decide)
  obtain ⟨k, l, hkl, hs⟩ : ∃ k l, k ≠ l ∧ S.sg Q R (a k) = S.sg Q R (a l) := by
    rcases sg_eq_or S (ha 0) with h0 | h0 <;> rcases sg_eq_or S (ha 1) with h1 | h1 <;>
      rcases sg_eq_or S (ha 2) with h2 | h2 <;>
      first
      | exact ⟨0, 1, by decide, h0.trans h1.symm⟩
      | exact ⟨0, 2, by decide, h0.trans h2.symm⟩
      | exact ⟨1, 2, by decide, h1.trans h2.symm⟩
  exact hkl ((h k l).1 (H 7 A S P Q R (a k) (a l) (b l) (b k) c (ha k) (ha l) (hb l) (hb k) hc hs
    ((h k k).2 rfl) ((h l l).2 rfl) (by simp)))

end ThreeVertexLineCoverPseudolineArrangements.HelperTests
