/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVertexLineCoverPseudolineArrangements.Main
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Witnesses and tests

Every hypothesis of a compared theorem is satisfied by an explicit example, and every definition
of the statement has a test that holds and a test that fails. The definitions that only the proofs
use are tested in `HelperTests.lean`. The running example is the triangle formed by the three
coordinate lines of the projective plane.
-/

public section

namespace ThreeVertexLineCoverPseudolineArrangements

open Real Topology

/-! ## Coordinates -/

/-- The `k`-th coordinate vector, as a point of the unit sphere. -/
@[expose] noncomputable def basisPt (k : Fin 3) : S2 :=
  ⟨EuclideanSpace.single k 1, by simp⟩

private theorem inner_coord (x y : E3) :
    (inner ℝ x y : ℝ) = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

private theorem norm_sq_coord (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]; ring

private theorem ext_coord {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i; fin_cases i <;> assumption

private theorem sphere_coord (x : S2) :
    (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 = 1 := by
  rw [← norm_sq_coord, norm_S2]; norm_num

private theorem basisPt_apply (k i : Fin 3) : (basisPt k : E3) i = if i = k then 1 else 0 := by
  simp [basisPt]

private theorem basisPt_self (k : Fin 3) : (basisPt k : E3) k = 1 := by simp [basisPt_apply]

private theorem basisPt_ne {k i : Fin 3} (h : i ≠ k) : (basisPt k : E3) i = 0 := by
  simp [basisPt_apply, h]

theorem finrank_E3 : Module.finrank ℝ E3 = 3 := by simp

theorem finrank_E3_ne_two : Module.finrank ℝ E3 ≠ 2 := by simp

theorem basisPt_mem_S2 : ∃ x : S2, (x : E3) = EuclideanSpace.single 0 1 := ⟨basisPt 0, rfl⟩

theorem zero_not_S2 : ¬ ∃ x : S2, (x : E3) = 0 := by
  rintro ⟨x, hx⟩
  have := norm_S2 x
  rw [hx, norm_zero] at this
  exact zero_ne_one this

/-! ## The projective plane -/

theorem sameOrAntipodal_neg : SameOrAntipodal (basisPt 0) (-basisPt 0) :=
  Or.inr (neg_neg _).symm

private theorem basisPt_not_sameOrAntipodal {i j : Fin 3} (h : i ≠ j) :
    ¬ SameOrAntipodal (basisPt i) (basisPt j) := by
  rintro (h' | h')
  · have := congrArg (fun x : S2 => (x : E3) i) h'
    simp [basisPt_apply, h] at this
  · have := congrArg (fun x : S2 => (x : E3) i) h'
    simp [basisPt_apply, h] at this

theorem not_sameOrAntipodal_basisPt : ¬ SameOrAntipodal (basisPt 0) (basisPt 1) :=
  basisPt_not_sameOrAntipodal (by decide)

theorem toRP2_antipodal : toRP2 (-basisPt 0) = toRP2 (basisPt 0) := toRP2_neg _

theorem toRP2_basisPt_injective : Function.Injective fun k => toRP2 (basisPt k) := by
  intro i j h
  by_contra hne
  exact basisPt_not_sameOrAntipodal hne (toRP2_eq_iff.1 h)

theorem toRP2_basisPt_ne : toRP2 (basisPt 0) ≠ toRP2 (basisPt 1) :=
  toRP2_basisPt_injective.ne (by decide)

theorem exists_two_points_RP2 : ∃ p q : RP2, p ≠ q := ⟨_, _, toRP2_basisPt_ne⟩

theorem RP2_not_subsingleton : ¬ Subsingleton RP2 := fun h => toRP2_basisPt_ne (h.elim _ _)

/-! ## Lines with a given normal -/

private theorem finrank_perp {m : E3} (hm : m ≠ 0) :
    Module.finrank ℝ ((ℝ ∙ m)ᗮ : Submodule ℝ E3) = 2 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ m)
  rw [finrank_span_singleton hm, finrank_E3] at h1
  omega

private theorem mem_perp {m x : E3} : x ∈ (ℝ ∙ m)ᗮ ↔ (inner ℝ m x : ℝ) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

private theorem single_ne (k : Fin 3) : (basisPt k : E3) ≠ 0 := fun h => by
  have := basisPt_self k
  rw [h] at this
  simp at this

private theorem inner_basisPt (k : Fin 3) (x : E3) : (inner ℝ (basisPt k : E3) x : ℝ) = x k := by
  fin_cases k <;> simp [inner_coord, basisPt_apply]

private theorem projLine_coord (k : Fin 3) :
    projLine (ℝ ∙ (basisPt k : E3))ᗮ = toRP2 '' {x : S2 | (x : E3) k = 0} := by
  unfold projLine
  congr 1
  ext x
  change (x : E3) ∈ (ℝ ∙ (basisPt k : E3))ᗮ ↔ (x : E3) k = 0
  rw [mem_perp, inner_basisPt]

theorem basisPt_mem_projLine : toRP2 (basisPt 1) ∈ projLine (ℝ ∙ (basisPt 0 : E3))ᗮ := by
  rw [toRP2_mem_projLine, mem_perp, inner_basisPt]
  exact basisPt_ne (by decide)

theorem basisPt_notMem_projLine : ¬ toRP2 (basisPt 0) ∈ projLine (ℝ ∙ (basisPt 0 : E3))ᗮ := by
  rw [toRP2_mem_projLine, mem_perp, inner_basisPt, basisPt_self]
  exact one_ne_zero

/-! ## Simple closed curves and pseudolines -/

theorem coordinate_line_isSimpleClosedCurve :
    IsSimpleClosedCurve (toRP2 '' {x : S2 | (x : E3) 0 = 0}) := by
  rw [← projLine_coord]
  exact isSimpleClosedCurve_projLine (finrank_perp (single_ne 0))

theorem point_not_isSimpleClosedCurve (p : RP2) : ¬ IsSimpleClosedCurve {p} := by
  rintro ⟨γ, -, hinj, hr⟩
  have h : ∀ z, γ z = p := fun z => by
    have : γ z ∈ Set.range γ := ⟨z, rfl⟩
    rwa [hr] at this
  have h1 : (1 : Circle) = Circle.exp π := hinj ((h _).trans (h _).symm)
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  simp only [Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I] at h2
  norm_num at h2

theorem coordinate_line_isPseudoline : IsPseudoline (toRP2 '' {x : S2 | (x : E3) 0 = 0}) := by
  rw [← projLine_coord]
  exact isPseudoline_projLine (finrank_perp (single_ne 0))

private theorem circle_coord (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  linarith

/-- A small round circle is a simple closed curve; the next test says that it is not a
pseudoline. -/
theorem small_circle_isSimpleClosedCurve :
    IsSimpleClosedCurve (toRP2 '' {x : S2 | (x : E3) 0 = 3 / 5}) := by
  have hn : ∀ z : Circle, ‖(!₂[3 / 5, 4 / 5 * (z : ℂ).re, 4 / 5 * (z : ℂ).im] : E3)‖ = 1 := by
    intro z
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_coord]
    have := circle_coord z
    simp
    linarith
  let g : Circle → S2 := fun z =>
    ⟨!₂[3 / 5, 4 / 5 * (z : ℂ).re, 4 / 5 * (z : ℂ).im], by simpa using hn z⟩
  have g0 : ∀ z, (g z : E3) 0 = 3 / 5 := fun z => by simp [g]
  have g1 : ∀ z, (g z : E3) 1 = 4 / 5 * (z : ℂ).re := fun z => by simp [g]
  have g2 : ∀ z, (g z : E3) 2 = 4 / 5 * (z : ℂ).im := fun z => by simp [g]
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h1 : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have h2 : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    fin_cases i
    · exact continuous_const
    · exact continuous_const.mul h1
    · exact continuous_const.mul h2
  refine ⟨toRP2 ∘ g, continuous_toRP2.comp hg, ?_, ?_⟩
  · intro z w h
    rcases toRP2_eq_iff.1 h with h | h
    · have e1 := g1 z
      have e2 := g2 z
      rw [h, g1] at e1
      rw [h, g2] at e2
      exact Circle.ext (Complex.ext (by linarith) (by linarith))
    · have e0 := g0 z
      rw [h] at e0
      have := g0 w
      simp only [Metric.sphere, coe_neg_sphere, PiLp.neg_apply] at e0
      linarith
  · ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨g z, g0 z, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : (x : E3) 0 = 3 / 5 := hx
      have hs := sphere_coord x
      rw [hx'] at hs
      have hz : ‖(⟨5 / 4 * (x : E3) 1, 5 / 4 * (x : E3) 2⟩ : ℂ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
        linarith
      let z : Circle := ⟨⟨5 / 4 * (x : E3) 1, 5 / 4 * (x : E3) 2⟩, mem_sphere_zero_iff_norm.2 hz⟩
      refine ⟨z, congrArg toRP2 (Subtype.ext (ext_coord ?_ ?_ ?_))⟩
      · rw [g0, hx']
      · rw [g1]; simp only [z]; ring
      · rw [g2]; simp only [z]; ring

/-- A small round circle is not a pseudoline: its complement is not connected. -/
theorem small_circle_not_isPseudoline :
    ¬ IsPseudoline (toRP2 '' {x : S2 | (x : E3) 0 = 3 / 5}) := by
  rintro ⟨-, hconn⟩
  have hφ : ∀ x y : S2, SameOrAntipodal x y → |(x : E3) 0| = |(y : E3) 0| := by
    rintro x y (rfl | rfl)
    · rfl
    · simp
  let φ : RP2 → ℝ := Quot.lift (fun x : S2 => |(x : E3) 0|) hφ
  have hc : Continuous φ := continuous_quot_lift _ (by fun_prop)
  have hmem : ∀ x : S2, |(x : E3) 0| ≠ 3 / 5 →
      toRP2 x ∈ (toRP2 '' {x : S2 | (x : E3) 0 = 3 / 5})ᶜ := by
    rintro x hx ⟨y, hy, hxy⟩
    apply hx
    have h1 : φ (toRP2 y) = φ (toRP2 x) := congrArg φ hxy
    have h2 : |(y : E3) 0| = |(x : E3) 0| := h1
    have hy' : (y : E3) 0 = 3 / 5 := hy
    rw [← h2, hy']
    norm_num
  have h0 : φ (toRP2 (basisPt 1)) = 0 := by
    change |(basisPt 1 : E3) 0| = 0
    simp [basisPt_apply]
  have h1 : φ (toRP2 (basisPt 0)) = 1 := by
    change |(basisPt 0 : E3) 0| = 1
    simp [basisPt_apply]
  have m0 := hmem (basisPt 1) (by simp [basisPt_apply]; norm_num)
  have m1 := hmem (basisPt 0) (by simp [basisPt_apply]; norm_num)
  have hI := (hconn.isPreconnected.image φ hc.continuousOn).Icc_subset
    ⟨_, m0, h0⟩ ⟨_, m1, h1⟩
  obtain ⟨q, hq, hq'⟩ := hI (show (3 / 5 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  obtain ⟨x, rfl⟩ := toRP2_surjective q
  have hx : |(x : E3) 0| = 3 / 5 := hq'
  rcases (abs_eq (by norm_num)).1 hx with h | h
  · exact hq ⟨x, h, rfl⟩
  · exact hq ⟨-x, by simp [h], toRP2_neg x⟩

/-! ## Crossings -/

private theorem mem_coord_line {x : S2} {k : Fin 3} :
    toRP2 x ∈ toRP2 '' {x : S2 | (x : E3) k = 0} ↔ (x : E3) k = 0 := by
  rw [← projLine_coord, toRP2_mem_projLine, mem_perp, inner_basisPt]

theorem coordinate_lines_cross :
    CrossAt (toRP2 '' {x : S2 | (x : E3) 0 = 0}) (toRP2 '' {x : S2 | (x : E3) 1 = 0})
      (toRP2 (basisPt 2)) := by
  rw [← projLine_coord, ← projLine_coord]
  refine crossAt_projLine (finrank_perp (single_ne 0)) (finrank_perp (single_ne 1)) ?_ ?_ ?_
  · rw [mem_perp, inner_basisPt]; exact basisPt_ne (by decide)
  · rw [mem_perp, inner_basisPt]; exact basisPt_ne (by decide)
  · intro x h0 h1
    rw [mem_perp, inner_basisPt] at h0 h1
    exact ⟨x 2, ext_coord (by simp [h0, basisPt_apply]) (by simp [h1, basisPt_apply])
      (by simp [basisPt_apply])⟩

/-- No set crosses itself. -/
theorem not_crossAt_self (L : Set RP2) (p : RP2) : ¬ CrossAt L L p := by
  rintro ⟨e, hp, h0, h⟩
  have hc : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := by fun_prop
  have hT : (0, 0) ∈ e.target := by rw [← h0]; exact e.map_source hp
  have hU : (fun s : ℝ => ((s, 0) : ℝ × ℝ)) ⁻¹' e.target ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hT)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hs : ((ε / 2, 0) : ℝ × ℝ) ∈ e.target := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have h1 := h _ (e.map_target hs)
  rw [e.right_inv hs] at h1
  have h2 := h1.2.1 (h1.1.2 rfl)
  simp only at h2
  linarith

/-! ## Arrangements -/

/-- The three coordinate lines form an arrangement. -/
theorem exists_coordinate_triangle :
    ∃ A : PseudolineArrangement 3, ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0} := by
  obtain ⟨A, hA⟩ := exists_line_arrangement 3 (fun i => (ℝ ∙ (basisPt i : E3))ᗮ)
    (fun i => finrank_perp (single_ne i)) (fun i j h => by
      by_contra hne
      have h1 : (basisPt i : E3) ∈ (ℝ ∙ (basisPt j : E3))ᗮ := by
        rw [mem_perp, inner_basisPt]; exact basisPt_ne (Ne.symm hne)
      have h' : (ℝ ∙ (basisPt i : E3))ᗮ = (ℝ ∙ (basisPt j : E3))ᗮ := h
      rw [← h', mem_perp, inner_basisPt, basisPt_self] at h1
      exact one_ne_zero h1)
  exact ⟨A, fun i => (hA i).trans (projLine_coord i)⟩

theorem arrangement_curves_ne {n : ℕ} (A : PseudolineArrangement n) (i j : Fin n) (h : i ≠ j) :
    A.curve i ≠ A.curve j := A.injective.ne h

/-- One line repeated is not an arrangement. -/
theorem repeated_line_not_arrangement (L : Set RP2) :
    ¬ ∃ A : PseudolineArrangement 2, ∀ i, A.curve i = L := by
  rintro ⟨A, hA⟩
  exact A.injective.ne (by decide : (0 : Fin 2) ≠ 1) ((hA 0).trans (hA 1).symm)

/-- The three vertices of the coordinate triangle. -/
@[expose] noncomputable def corners : Finset RP2 :=
  Finset.univ.map ⟨fun k => toRP2 (basisPt k), toRP2_basisPt_injective⟩

private theorem corners_card : corners.card = 3 := by simp [corners]

private theorem mem_curve (A : PseudolineArrangement 3)
    (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) (x : S2) (i : Fin 3) :
    toRP2 x ∈ A.curve i ↔ (x : E3) i = 0 := by
  rw [hA, mem_coord_line]

private theorem triangle_vertexSet (A : PseudolineArrangement 3)
    (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) :
    A.vertexSet = Set.range fun k => toRP2 (basisPt k) := by
  ext q
  obtain ⟨x, rfl⟩ := toRP2_surjective q
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    rw [mem_curve A hA] at hi hj
    have hthird : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ l, l ≠ k → l = i ∨ l = j := by decide
    obtain ⟨k, hk⟩ := hthird i j hij
    refine ⟨k, (toRP2_eq_of_smul (c := (x : E3) k) ?_).symm⟩
    ext l
    by_cases hl : l = k
    · subst hl; simp [basisPt_apply]
    · rcases hk l hl with rfl | rfl
      · simp [basisPt_apply, hl, hi]
      · simp [basisPt_apply, hl, hj]
  · rintro ⟨k, hk⟩
    have hk' : toRP2 (basisPt k) = toRP2 x := hk
    rw [← hk']
    have htwo : ∀ k : Fin 3, ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
    obtain ⟨i, j, hij, hi, hj⟩ := htwo k
    exact ⟨i, j, hij, (mem_curve A hA _ _).2 (basisPt_ne hi), (mem_curve A hA _ _).2 (basisPt_ne hj)⟩

/-- The coordinate lines have a vertex. -/
theorem basisPt_mem_vertexSet (A : PseudolineArrangement 3)
    (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) (k : Fin 3) :
    toRP2 (basisPt k) ∈ A.vertexSet := by
  rw [triangle_vertexSet A hA]; exact ⟨k, rfl⟩

/-- A point on only one of the three lines is not a vertex. -/
theorem notMem_vertexSet (A : PseudolineArrangement 3)
    (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) (x : S2) (h1 : (x : E3) 1 ≠ 0) (h2 : (x : E3) 2 ≠ 0) :
    ¬ toRP2 x ∈ A.vertexSet := by
  rintro ⟨i, j, hij, hi, hj⟩
  rw [mem_curve A hA] at hi hj
  have h : ∀ l : Fin 3, (x : E3) l = 0 → l = 0 := by
    intro l hl
    fin_cases l
    · rfl
    · exact absurd hl h1
    · exact absurd hl h2
  exact hij ((h i hi).trans (h j hj).symm)

theorem triangle_vertsOn (A : PseudolineArrangement 3)
    (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) (i : Fin 3) :
    A.vertsOn i = 2 := by
  have h : A.vertexSet ∩ A.curve i =
      (fun k => toRP2 (basisPt k)) '' ((Finset.univ.erase i : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [triangle_vertexSet A hA]
    ext q
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      refine ⟨k, ?_, rfl⟩
      have h1 := (mem_curve A hA _ _).1 hk
      have hki : k ≠ i := by
        rintro rfl
        rw [basisPt_self] at h1
        exact one_ne_zero h1
      simpa using hki
    · rintro ⟨k, hk, rfl⟩
      have hki : k ≠ i := by simpa using hk
      exact ⟨⟨k, rfl⟩, (mem_curve A hA _ _).2 (basisPt_ne hki.symm)⟩
  rw [PseudolineArrangement.vertsOn, h, Set.ncard_image_of_injective _ toRP2_basisPt_injective,
    Set.ncard_coe_finset]
  simp

theorem triangle_vertsOn_ne_three (A : PseudolineArrangement 3)
    (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) (i : Fin 3) :
    A.vertsOn i ≠ 3 := by
  rw [triangle_vertsOn A hA]; decide

theorem triangle_not_isPencil (A : PseudolineArrangement 3)
    (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) :
    ¬ A.IsPencil := by
  rintro ⟨p, hp⟩
  obtain ⟨x, rfl⟩ := toRP2_surjective p
  have h := sphere_coord x
  rw [(mem_curve A hA _ _).1 (hp 0), (mem_curve A hA _ _).1 (hp 1),
    (mem_curve A hA _ _).1 (hp 2)] at h
  norm_num at h

theorem corners_subset_vertexSet (A : PseudolineArrangement 3)
    (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) :
    (corners : Set RP2) ⊆ A.vertexSet := by
  intro p hp
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
  exact basisPt_mem_vertexSet A hA k

/-- Every coordinate line passes through at least one of the three corners. -/
theorem triangle_linesMeeting (A : PseudolineArrangement 3)
    (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) :
    A.linesMeeting corners = Set.univ := by
  refine Set.eq_univ_of_forall fun i => ?_
  have hne : ∀ i : Fin 3, ∃ k, i ≠ k := by decide
  obtain ⟨k, hk⟩ := hne i
  exact ⟨toRP2 (basisPt k), Finset.mem_map.2 ⟨k, Finset.mem_univ _, rfl⟩,
    (mem_curve A hA _ _).2 (basisPt_ne hk)⟩

theorem triangle_linesMeeting_ncard (A : PseudolineArrangement 3)
    (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) :
    (A.linesMeeting corners).ncard = 3 := by
  rw [triangle_linesMeeting A hA, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The line `x = 0` does not pass through the corner `(1, 0, 0)`. -/
theorem zero_notMem_linesMeeting (A : PseudolineArrangement 3)
    (hA : ∀ i, A.curve i = toRP2 '' {x : S2 | (x : E3) i = 0}) :
    ¬ (0 : Fin 3) ∈ A.linesMeeting {toRP2 (basisPt 0)} := by
  rintro ⟨p, hp, h⟩
  rw [Finset.mem_singleton.1 hp, mem_curve A hA, basisPt_self] at h
  exact one_ne_zero h

/-- Any two crossing pseudolines form a pencil. -/
theorem two_curves_isPencil (A : PseudolineArrangement 2) : A.IsPencil := by
  obtain ⟨p, hp, -⟩ := A.cross 0 1 (by decide)
  have h : p ∈ A.curve 0 ∩ A.curve 1 := by rw [hp]; rfl
  exact ⟨p, fun i => by fin_cases i; exacts [h.1, h.2]⟩

/-- An arrangement whose pseudolines do not all pass through one point has at least three. -/
theorem three_le_of_not_isPencil {n : ℕ} (A : PseudolineArrangement n) (hA : ¬ A.IsPencil) :
    3 ≤ n := by
  by_contra hn
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn' with rfl | rfl | rfl
  · exact hA ⟨toRP2 (basisPt 0), fun i => i.elim0⟩
  · obtain ⟨γ, -, -, hγ⟩ := (A.isPseudoline 0).1
    refine hA ⟨γ 1, fun i => ?_⟩
    rw [Subsingleton.elim i 0, ← hγ]
    exact ⟨1, rfl⟩
  · exact hA (two_curves_isPencil A)

/-! ## Witnesses for the hypotheses of the compared theorems -/

theorem witness_three_center_max : ∃ (K : ℕ) (_ : 2 ≤ K), True := ⟨2, le_rfl, trivial⟩

theorem witness_three_center_max_straight : ∃ (K : ℕ) (_ : 2 ≤ K), True := ⟨2, le_rfl, trivial⟩

theorem witness_two_le_vertsOn :
    ∃ (n : ℕ) (A : PseudolineArrangement n) (_ : ¬ A.IsPencil) (_ : Fin n), True := by
  obtain ⟨A, hA⟩ := exists_coordinate_triangle
  exact ⟨3, A, triangle_not_isPencil A hA, 0, trivial⟩

/-- For `K = 2` the coordinate lines satisfy every condition in the main theorem and attain the
value `3`, and they are straight. -/
theorem triangle_attains_three :
    ∃ (n : ℕ) (A : PseudolineArrangement n) (S : Finset RP2),
      (∀ i, ∃ W : Submodule ℝ E3, Module.finrank ℝ W = 2 ∧ A.curve i = projLine W) ∧
        3 ≤ n ∧ ¬ A.IsPencil ∧ (∀ i, A.vertsOn i ≤ 2) ∧
          (S : Set RP2) ⊆ A.vertexSet ∧ S.card = 3 ∧ 3 = (A.linesMeeting S).ncard := by
  obtain ⟨A, hA⟩ := exists_coordinate_triangle
  exact ⟨3, A, corners,
    fun i => ⟨(ℝ ∙ (basisPt i : E3))ᗮ, finrank_perp (single_ne i),
      (hA i).trans (projLine_coord i).symm⟩,
    le_rfl, triangle_not_isPencil A hA, fun i => (triangle_vertsOn A hA i).le,
    corners_subset_vertexSet A hA, corners_card, (triangle_linesMeeting_ncard A hA).symm⟩

end ThreeVertexLineCoverPseudolineArrangements
