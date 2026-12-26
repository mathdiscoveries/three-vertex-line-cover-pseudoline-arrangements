/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVertexLineCoverPseudolineArrangements.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Straight lines form pseudoline arrangements

Distinct projective lines are pseudolines, and any two of them meet in one point and cross there.
-/

public section

namespace ThreeVertexLineCoverPseudolineArrangements

open Real Topology

/-! ## The quotient map -/

theorem sameOrAntipodal_equivalence : Equivalence SameOrAntipodal where
  refl x := Or.inl rfl
  symm := by
    rintro x y (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  trans := by
    rintro x y z (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)

theorem toRP2_eq_iff {x y : S2} : toRP2 x = toRP2 y ↔ x = y ∨ x = -y := by
  unfold toRP2
  rw [Quot.eq, sameOrAntipodal_equivalence.eqvGen_iff]
  rfl

theorem toRP2_neg (x : S2) : toRP2 (-x) = toRP2 x := toRP2_eq_iff.2 (Or.inr rfl)

theorem toRP2_surjective : Function.Surjective toRP2 := Quot.mk_surjective

theorem continuous_toRP2 : Continuous toRP2 := continuous_quot_mk

theorem isQuotientMap_toRP2 : IsQuotientMap toRP2 := isQuotientMap_quot_mk

theorem toRP2_mem_projLine {W : Submodule ℝ E3} {x : S2} :
    toRP2 x ∈ projLine W ↔ (x : E3) ∈ W := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases toRP2_eq_iff.1 hxy with rfl | rfl
    · exact hy
    · have h : ((-x : S2) : E3) ∈ W := hy
      simpa using h
  · exact fun h => ⟨x, h, rfl⟩

/-- The point of the sphere in the direction of a nonzero vector. -/
@[expose] noncomputable def dir (w : E3) (hw : w ≠ 0) : S2 :=
  ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw]⟩

theorem dir_coe (w : E3) (hw : w ≠ 0) : (dir w hw : E3) = ‖w‖⁻¹ • w := rfl

theorem norm_S2 (x : S2) : ‖(x : E3)‖ = 1 := by simp

/-- Unit vectors on one line through the origin give the same projective point. -/
theorem toRP2_eq_of_smul {x y : S2} {c : ℝ} (h : (x : E3) = c • (y : E3)) :
    toRP2 x = toRP2 y := by
  have hc : |c| = 1 := by
    have := congrArg norm h
    simpa [norm_smul] using this.symm
  rcases (abs_eq zero_le_one).1 hc with rfl | rfl
  · exact toRP2_eq_iff.2 (Or.inl (Subtype.ext (by simpa using h)))
  · exact toRP2_eq_iff.2 (Or.inr (Subtype.ext (by simpa using h)))

/-! ## Normals and bases -/

theorem exists_normal {W : Submodule ℝ E3} (hW : Module.finrank ℝ W = 2) :
    ∃ m : E3, ‖m‖ = 1 ∧ ∀ x, x ∈ W ↔ inner ℝ m x = 0 := by
  have h1 : Module.finrank ℝ Wᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal W
    rw [hW, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 h1
  have hv' : (v : E3) ≠ 0 := fun h => hv (Subtype.ext h)
  refine ⟨‖(v : E3)‖⁻¹ • (v : E3), by simp [norm_smul, hv'], fun x => ?_⟩
  rw [real_inner_smul_left, mul_eq_zero, inv_eq_zero, norm_eq_zero, or_iff_right hv']
  constructor
  · intro hx
    rw [real_inner_comm]
    exact v.2 x hx
  · intro hx
    rw [← Submodule.orthogonal_orthogonal W]
    intro u hu
    obtain ⟨c, hc⟩ := hspan ⟨u, hu⟩
    have hc' : c • (v : E3) = u := congrArg Subtype.val hc
    rw [← hc', real_inner_smul_left, hx, mul_zero]

theorem exists_plane_basis {W : Submodule ℝ E3} (hW : Module.finrank ℝ W = 2) :
    ∃ u v : E3, u ∈ W ∧ v ∈ W ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
      ∀ x ∈ W, x = (inner ℝ u x : ℝ) • u + (inner ℝ v x : ℝ) • v := by
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  refine ⟨b 0, b 1, (b 0).2, (b 1).2, ?_, ?_, ?_, fun x hx => ?_⟩
  · exact b.orthonormal.1 0
  · exact b.orthonormal.1 1
  · exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  · have h := congrArg Subtype.val (b.sum_repr' ⟨x, hx⟩)
    rw [Fin.sum_univ_two] at h
    exact h.symm

/-! ## A projective line is a simple closed curve -/

theorem exists_cos_sin {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ∃ t, cos t = x ∧ sin t = y := by
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  refine ⟨Complex.arg ⟨x, y⟩, ?_, ?_⟩
  · have := Complex.norm_mul_cos_arg ⟨x, y⟩
    simpa [hn] using this
  · have := Complex.norm_mul_sin_arg ⟨x, y⟩
    simpa [hn] using this

theorem norm_cos_sin {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (t : ℝ) :
    ‖cos t • u + sin t • v‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, huv, hu, hv]
  simp

theorem isSimpleClosedCurve_projLine {W : Submodule ℝ E3} (hW : Module.finrank ℝ W = 2) :
    IsSimpleClosedCurve (projLine W) := by
  obtain ⟨u, v, huW, hvW, hu, hv, huv, hrep⟩ := exists_plane_basis hW
  let g : ℝ → S2 := fun t => ⟨cos t • u + sin t • v, by simpa using norm_cos_sin hu hv huv t⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  let f : ℝ → RP2 := fun t => toRP2 (g t)
  have hf : Continuous f := continuous_toRP2.comp hg
  have hper : Function.Periodic f π := by
    intro t
    refine toRP2_eq_iff.2 (Or.inr (Subtype.ext ?_))
    simp [g, cos_add_pi, sin_add_pi, add_comm]
  let F : AddCircle π → RP2 := hper.lift
  have hF : Continuous F := continuous_quot_lift _ hf
  have hinj : Function.Injective F := by
    intro a b
    induction a using QuotientAddGroup.induction_on with | H s => ?_
    induction b using QuotientAddGroup.induction_on with | H t => ?_
    intro h
    have h' : toRP2 (g s) = toRP2 (g t) := h
    have key : ∃ c : ℝ, cos s = c * cos t ∧ sin s = c * sin t := by
      have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
      have hvv : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
      have hvu : inner ℝ v u = (0 : ℝ) := by rw [real_inner_comm]; exact huv
      have cu : ∀ r : ℝ, inner ℝ u ((g r : S2) : E3) = cos r := by
        intro r
        simp only [g, inner_add_right, real_inner_smul_right, huu, huv]; ring
      have cv : ∀ r : ℝ, inner ℝ v ((g r : S2) : E3) = sin r := by
        intro r
        simp only [g, inner_add_right, real_inner_smul_right, hvv, hvu]; ring
      rcases toRP2_eq_iff.1 h' with h | h
      · exact ⟨1, by rw [← cu, ← cu, h, one_mul], by rw [← cv, ← cv, h, one_mul]⟩
      · refine ⟨-1, ?_, ?_⟩
        · rw [← cu, ← cu, h]; simp
        · rw [← cv, ← cv, h]; simp
    obtain ⟨c, h1, h2⟩ := key
    have h3 : sin (s - t) = 0 := by rw [sin_sub, h1, h2]; ring
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h3
    refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [zsmul_eq_mul]; exact hk⟩
  let e : Circle ≃ₜ AddCircle π := (AddCircle.homeomorphCircle pi_ne_zero).symm
  refine ⟨F ∘ e, hF.comp e.continuous, hinj.comp e.injective, ?_⟩
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    induction a using QuotientAddGroup.induction_on with | H s => ?_
    exact ⟨g s, W.add_mem (W.smul_mem _ huW) (W.smul_mem _ hvW), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' := hrep x hx
    have hsq : (inner ℝ u (x : E3) : ℝ) ^ 2 + (inner ℝ v (x : E3) : ℝ) ^ 2 = 1 := by
      have h1 : ‖(x : E3)‖ ^ 2 = 1 := by rw [norm_S2]; norm_num
      rw [hx', norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, huv, hu, hv] at h1
      simpa using h1
    obtain ⟨t, ht1, ht2⟩ := exists_cos_sin hsq
    refine ⟨(t : AddCircle π), ?_⟩
    change toRP2 (g t) = toRP2 x
    refine congrArg toRP2 (Subtype.ext ?_)
    change cos t • u + sin t • v = x
    rw [ht1, ht2]
    exact hx'.symm

/-! ## The complement of a projective line is connected -/

theorem isConnected_compl_projLine {W : Submodule ℝ E3} (hW : Module.finrank ℝ W = 2) :
    IsConnected (projLine W)ᶜ := by
  obtain ⟨m, hm, hmem⟩ := exists_normal hW
  let H : Set E3 := {y | 0 < (inner ℝ m y : ℝ)}
  have hH0 : ∀ y ∈ H, y ≠ 0 := by
    rintro y hy rfl
    simp [H] at hy
  have hconv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    simp only [H, Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simpa using hy
    · have := mul_pos ha' hx
      have := mul_nonneg hb hy.le
      linarith
  have hmm : m ∈ H := by
    simp only [H, Set.mem_ofPred_eq, real_inner_self_eq_norm_sq, hm]; norm_num
  have hconn : IsConnected (Set.univ : Set H) := by
    have := isConnected_iff_connectedSpace.1 (hconv.isPathConnected ⟨m, hmm⟩).isConnected
    exact isConnected_univ
  let F : H → RP2 := fun y => toRP2 (dir y (hH0 y y.2))
  have hF : Continuous F := by
    refine continuous_toRP2.comp (Continuous.subtype_mk ?_ _)
    have hc : Continuous fun y : H => (y : E3) := continuous_subtype_val
    exact (hc.norm.inv₀ fun y => norm_ne_zero_iff.2 (hH0 y y.2)).smul hc
  have himg : F '' Set.univ = (projLine W)ᶜ := by
    ext q
    constructor
    · rintro ⟨y, -, rfl⟩ hq
      have h1 := (hmem _).1 (toRP2_mem_projLine.1 hq)
      rw [dir_coe, real_inner_smul_right, mul_eq_zero, inv_eq_zero, norm_eq_zero] at h1
      rcases h1 with h1 | h1
      · exact hH0 y y.2 h1
      · exact absurd h1 (ne_of_gt y.2)
    · intro hq
      obtain ⟨x, rfl⟩ := toRP2_surjective q
      have hx : (inner ℝ m (x : E3) : ℝ) ≠ 0 := fun h => hq (toRP2_mem_projLine.2 ((hmem _).2 h))
      rcases lt_or_gt_of_ne hx with h | h
      · refine ⟨⟨-(x : E3), by simpa [H] using h⟩, trivial, ?_⟩
        exact toRP2_eq_of_smul (c := -1) (by simp [dir_coe])
      · refine ⟨⟨(x : E3), h⟩, trivial, ?_⟩
        exact toRP2_eq_of_smul (c := 1) (by simp [dir_coe])
  rw [← himg]
  exact hconn.image F hF.continuousOn

theorem isPseudoline_projLine {W : Submodule ℝ E3} (hW : Module.finrank ℝ W = 2) :
    IsPseudoline (projLine W) :=
  ⟨isSimpleClosedCurve_projLine hW, isConnected_compl_projLine hW⟩

theorem projLine_injective {W W' : Submodule ℝ E3} (h : projLine W = projLine W') : W = W' := by
  have key : ∀ {W W' : Submodule ℝ E3}, projLine W = projLine W' → W ≤ W' := by
    intro W W' h x hx
    by_cases h0 : x = 0
    · rw [h0]; exact W'.zero_mem
    have h1 : toRP2 (dir x h0) ∈ projLine W :=
      toRP2_mem_projLine.2 (by rw [dir_coe]; exact W.smul_mem _ hx)
    rw [h] at h1
    have h2 := toRP2_mem_projLine.1 h1
    rw [dir_coe] at h2
    exact (W'.smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.2 h0))).1 h2
  exact le_antisymm (key h) (key h.symm)

/-! ## Two projective lines cross in one point -/

theorem exists_common_direction {W W' : Submodule ℝ E3} (hW : Module.finrank ℝ W = 2)
    (hW' : Module.finrank ℝ W' = 2) (hne : W ≠ W') :
    ∃ x₀ : S2, (x₀ : E3) ∈ W ∧ (x₀ : E3) ∈ W' ∧
      ∀ x : E3, x ∈ W → x ∈ W' → ∃ c : ℝ, x = c • (x₀ : E3) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W W'
  have h2 : Module.finrank ℝ ↥(W ⊔ W') ≤ 3 := by
    simpa using Submodule.finrank_le (W ⊔ W')
  have h3 : Module.finrank ℝ ↥(W ⊓ W') < 2 := by
    by_contra hcon
    push Not at hcon
    have e1 : W ⊓ W' = W := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    have e2 : W ⊓ W' = W' := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
    exact hne (e1.symm.trans e2)
  have h4 : Module.finrank ℝ ↥(W ⊓ W') = 1 := by omega
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 h4
  have hv' : (v : E3) ≠ 0 := fun h => hv (Subtype.ext h)
  refine ⟨dir v hv', W.smul_mem _ v.2.1, W'.smul_mem _ v.2.2, fun x hx hx' => ?_⟩
  obtain ⟨c, hc⟩ := hspan ⟨x, hx, hx'⟩
  have hc' : c • (v : E3) = x := congrArg Subtype.val hc
  refine ⟨c * ‖(v : E3)‖, ?_⟩
  rw [dir_coe, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv'), mul_one, hc']

theorem crossAt_projLine {W W' : Submodule ℝ E3} (hW : Module.finrank ℝ W = 2)
    (hW' : Module.finrank ℝ W' = 2) {x₀ : S2} (h0 : (x₀ : E3) ∈ W) (h0' : (x₀ : E3) ∈ W')
    (hall : ∀ x : E3, x ∈ W → x ∈ W' → ∃ c : ℝ, x = c • (x₀ : E3)) :
    CrossAt (projLine W) (projLine W') (toRP2 x₀) := by
  obtain ⟨m, hm, hmem⟩ := exists_normal hW
  obtain ⟨m', hm', hmem'⟩ := exists_normal hW'
  have o1 : (inner ℝ m (x₀ : E3) : ℝ) = 0 := (hmem _).1 h0
  have o2 : (inner ℝ m' (x₀ : E3) : ℝ) = 0 := (hmem' _).1 h0'
  have o1' : (inner ℝ (x₀ : E3) m : ℝ) = 0 := by rw [real_inner_comm]; exact o1
  have o2' : (inner ℝ (x₀ : E3) m' : ℝ) = 0 := by rw [real_inner_comm]; exact o2
  have mm : (inner ℝ m m : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hm]; norm_num
  have mm' : (inner ℝ m' m' : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hm']; norm_num
  have xx : (inner ℝ (x₀ : E3) (x₀ : E3) : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_S2]; norm_num
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = inner ℝ m m' := ⟨_, rfl⟩
  have hc' : (inner ℝ m' m : ℝ) = c := by rw [real_inner_comm, hc]
  -- the normals are independent
  have hd : 1 - c ^ 2 ≠ 0 := by
    intro hd
    have h1 : m' - c • m = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_smul, hm, hm',
        real_inner_smul_right, hc', norm_eq_abs, mul_one, sq_abs]
      linarith
    have h2 : m' = c • m := sub_eq_zero.1 h1
    have h3 : m' ∈ W' := by
      obtain ⟨u, v, hu, hv, nu, nv, huv, -⟩ := exists_plane_basis hW
      have hsub : ∀ x, x ∈ W → x ∈ W' := fun x hx => (hmem' x).2 (by
        rw [h2, real_inner_smul_left, (hmem x).1 hx, mul_zero])
      obtain ⟨a, ha⟩ := hall u hu (hsub u hu)
      obtain ⟨b, hb⟩ := hall v hv (hsub v hv)
      rw [ha, hb, real_inner_smul_left, real_inner_smul_right, xx, mul_one] at huv
      rcases mul_eq_zero.1 huv with h | h
      · rw [ha, h] at nu; simp at nu
      · rw [hb, h] at nv; simp at nv
    have h4 := (hmem' _).1 h3
    rw [mm'] at h4
    exact one_ne_zero h4
  -- the dual basis
  let a : E3 := (1 - c ^ 2)⁻¹ • (m' - c • m)
  let b : E3 := (1 - c ^ 2)⁻¹ • (m - c • m')
  have ma : (inner ℝ m a : ℝ) = 0 := by
    simp only [a, real_inner_smul_right, inner_sub_right, mm, ← hc]; ring
  have m'a : (inner ℝ m' a : ℝ) = 1 := by
    simp only [a, real_inner_smul_right, inner_sub_right, mm', hc']
    rw [← pow_two, inv_mul_cancel₀ hd]
  have mb : (inner ℝ m b : ℝ) = 1 := by
    simp only [b, real_inner_smul_right, inner_sub_right, mm, ← hc]
    rw [← pow_two, inv_mul_cancel₀ hd]
  have m'b : (inner ℝ m' b : ℝ) = 0 := by
    simp only [b, real_inner_smul_right, inner_sub_right, mm', hc']; ring
  have xa : (inner ℝ (x₀ : E3) a : ℝ) = 0 := by
    simp only [a, real_inner_smul_right, inner_sub_right, o1', o2']; ring
  have xb : (inner ℝ (x₀ : E3) b : ℝ) = 0 := by
    simp only [b, real_inner_smul_right, inner_sub_right, o1', o2']; ring
  have hexp : ∀ x : E3, x = (inner ℝ (x₀ : E3) x : ℝ) • (x₀ : E3) + (inner ℝ m' x : ℝ) • a +
      (inner ℝ m x : ℝ) • b := by
    intro x
    let w := x - ((inner ℝ (x₀ : E3) x : ℝ) • (x₀ : E3) + (inner ℝ m' x : ℝ) • a +
      (inner ℝ m x : ℝ) • b)
    have w1 : (inner ℝ m w : ℝ) = 0 := by
      simp only [w, inner_sub_right, inner_add_right, real_inner_smul_right, o1, ma, mb]; ring
    have w2 : (inner ℝ m' w : ℝ) = 0 := by
      simp only [w, inner_sub_right, inner_add_right, real_inner_smul_right, o2, m'a, m'b]; ring
    have w3 : (inner ℝ (x₀ : E3) w : ℝ) = 0 := by
      simp only [w, inner_sub_right, inner_add_right, real_inner_smul_right, xx, xa, xb]; ring
    obtain ⟨k, hk⟩ := hall w ((hmem _).2 w1) ((hmem' _).2 w2)
    have hk0 : k = 0 := by
      rw [hk, real_inner_smul_right, xx, mul_one] at w3
      exact w3
    rw [hk0, zero_smul] at hk
    exact sub_eq_zero.1 hk
  -- the inverse chart
  have hne : ∀ st : ℝ × ℝ, (x₀ : E3) + st.1 • a + st.2 • b ≠ 0 := by
    intro st h
    have h1 : (inner ℝ (x₀ : E3) ((x₀ : E3) + st.1 • a + st.2 • b) : ℝ) = 1 := by
      simp only [inner_add_right, real_inner_smul_right, xx, xa, xb]; ring
    rw [h, inner_zero_right] at h1
    exact zero_ne_one h1
  let chart : S2 → ℝ × ℝ := fun x =>
    ((inner ℝ m' (x : E3) : ℝ) / inner ℝ (x₀ : E3) (x : E3),
      (inner ℝ m (x : E3) : ℝ) / inner ℝ (x₀ : E3) (x : E3))
  have hchart : ∀ x y, SameOrAntipodal x y → chart x = chart y := by
    rintro x y (rfl | rfl)
    · rfl
    · simp [chart, neg_div_neg_eq]
  let U : Set RP2 := toRP2 '' {x : S2 | (inner ℝ (x₀ : E3) (x : E3) : ℝ) ≠ 0}
  have hU : ∀ x : S2, toRP2 x ∈ U ↔ (inner ℝ (x₀ : E3) (x : E3) : ℝ) ≠ 0 := by
    intro x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases toRP2_eq_iff.1 hxy with rfl | rfl
      · exact hy
      · simpa using hy
    · exact fun h => ⟨x, h, rfl⟩
  have hUpre : toRP2 ⁻¹' U = {x : S2 | (inner ℝ (x₀ : E3) (x : E3) : ℝ) ≠ 0} :=
    Set.ext hU
  have hVopen : IsOpen {x : S2 | (inner ℝ (x₀ : E3) (x : E3) : ℝ) ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hUopen : IsOpen U := by
    rw [← isQuotientMap_toRP2.isOpen_preimage, hUpre]
    exact hVopen
  let inv : ℝ × ℝ → RP2 := fun st => toRP2 (dir _ (hne st))
  have hinv : Continuous inv := by
    refine continuous_toRP2.comp (Continuous.subtype_mk ?_ _)
    have hc : Continuous fun st : ℝ × ℝ => (x₀ : E3) + st.1 • a + st.2 • b := by fun_prop
    exact (hc.norm.inv₀ fun y => norm_ne_zero_iff.2 (hne y)).smul hc
  let e : OpenPartialHomeomorph RP2 (ℝ × ℝ) :=
    { toFun := Quot.lift chart hchart
      invFun := inv
      source := U
      target := Set.univ
      map_source' := fun _ _ => trivial
      map_target' := by
        intro st _
        rw [hU, dir_coe, real_inner_smul_right]
        have h1 : (inner ℝ (x₀ : E3) ((x₀ : E3) + st.1 • a + st.2 • b) : ℝ) = 1 := by
          simp only [inner_add_right, real_inner_smul_right, xx, xa, xb]; ring
        rw [h1, mul_one]
        exact inv_ne_zero (norm_ne_zero_iff.2 (hne st))
      left_inv' := by
        rintro _ ⟨x, hx, rfl⟩
        have hx' : (inner ℝ (x₀ : E3) (x : E3) : ℝ) ≠ 0 := hx
        have h1 : (x₀ : E3) + (chart x).1 • a + (chart x).2 • b =
            (inner ℝ (x₀ : E3) (x : E3) : ℝ)⁻¹ • (x : E3) := by
          have h2 := congrArg (fun z => (inner ℝ (x₀ : E3) (x : E3) : ℝ)⁻¹ • z) (hexp x)
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hx', one_smul] at h2
          rw [h2]
          simp only [chart, div_eq_inv_mul]
        refine toRP2_eq_of_smul (c := ‖(x₀ : E3) + (chart x).1 • a + (chart x).2 • b‖⁻¹ *
          (inner ℝ (x₀ : E3) (x : E3) : ℝ)⁻¹) ?_
        rw [← smul_smul, ← h1]
        rfl
      right_inv' := by
        intro st _
        have h0 := inv_ne_zero (norm_ne_zero_iff.2 (hne st))
        change chart (dir _ (hne st)) = st
        have h1 : (inner ℝ (x₀ : E3) ((x₀ : E3) + st.1 • a + st.2 • b) : ℝ) = 1 := by
          simp only [inner_add_right, real_inner_smul_right, xx, xa, xb]; ring
        have h2 : (inner ℝ m ((x₀ : E3) + st.1 • a + st.2 • b) : ℝ) = st.2 := by
          simp only [inner_add_right, real_inner_smul_right, o1, ma, mb]; ring
        have h3 : (inner ℝ m' ((x₀ : E3) + st.1 • a + st.2 • b) : ℝ) = st.1 := by
          simp only [inner_add_right, real_inner_smul_right, o2, m'a, m'b]; ring
        simp only [chart, dir_coe, real_inner_smul_right, h1, h2, h3]
        exact Prod.ext (by simp only; rw [mul_one, mul_div_cancel_left₀ _ h0])
          (by simp only; rw [mul_one, mul_div_cancel_left₀ _ h0])
      continuousOn_toFun := by
        rw [isQuotientMap_toRP2.continuousOn_isOpen_iff hUopen, hUpre]
        change ContinuousOn chart _
        refine ContinuousOn.prodMk ?_ ?_ <;>
        · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => hx
      continuousOn_invFun := hinv.continuousOn
      open_source := hUopen
      open_target := isOpen_univ }
  have he : ∀ x, e (toRP2 x) = chart x := fun _ => rfl
  refine ⟨e, (hU x₀).2 (by rw [xx]; exact one_ne_zero), ?_, ?_⟩
  · rw [he]
    simp only [chart, o1, o2, zero_div]
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : (inner ℝ (x₀ : E3) (x : E3) : ℝ) ≠ 0 := hx
    rw [he, toRP2_mem_projLine, toRP2_mem_projLine, hmem, hmem']
    simp only [chart, div_eq_zero_iff, hx', or_false, and_self]

/-- Distinct straight lines of the projective plane form a pseudoline arrangement. -/
theorem exists_line_arrangement (n : ℕ) (W : Fin n → Submodule ℝ E3)
    (hW : ∀ i, Module.finrank ℝ (W i) = 2) (hinj : Function.Injective W) :
    ∃ A : PseudolineArrangement n, ∀ i, A.curve i = projLine (W i) := by
  refine ⟨⟨fun i => projLine (W i), fun i => isPseudoline_projLine (hW i),
    fun i j h => hinj (projLine_injective h), fun i j hij => ?_⟩, fun i => rfl⟩
  obtain ⟨x₀, h1, h2, h3⟩ := exists_common_direction (hW i) (hW j) (hinj.ne hij)
  refine ⟨toRP2 x₀, ?_, crossAt_projLine (hW i) (hW j) h1 h2 h3⟩
  ext q
  obtain ⟨x, rfl⟩ := toRP2_surjective q
  rw [Set.mem_inter_iff, toRP2_mem_projLine, toRP2_mem_projLine, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨c, hc⟩ := h3 x hx hx'
    exact toRP2_eq_of_smul hc
  · intro h
    rcases toRP2_eq_iff.1 h with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨by simpa using h1, by simpa using h2⟩

end ThreeVertexLineCoverPseudolineArrangements
