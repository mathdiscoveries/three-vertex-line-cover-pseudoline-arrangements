/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVertexLineCoverPseudolineArrangements.Lift
public import ThreeVertexLineCoverPseudolineArrangements.LogLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An odd curve on the sphere separates opposite points

Let `Γ : ℝ → S2` be a path with `Γ (t + 1) = -Γ t`. Two opposite points of the sphere off the
path cannot be joined without crossing it (`not_joinedIn_neg`). The proof follows a continuous
logarithm of a nowhere zero function.
-/

public section

open Complex ComplexConjugate Set

namespace ThreeVertexLineCoverPseudolineArrangements

/-- The nonzero vectors off the cone over a curve. -/
@[expose] def OffCone (Q : ℝ → E3) : Set E3 := {x | x ≠ 0 ∧ ∀ t : ℝ, ∀ c : ℝ, 0 < c → x ≠ c • Q t}

theorem inner_eq_coords (b : OrthonormalBasis (Fin 3) ℝ E3) (v w : E3) :
    inner ℝ v w = inner ℝ (b 0) v * inner ℝ (b 0) w + inner ℝ (b 1) v * inner ℝ (b 1) w +
      inner ℝ (b 2) v * inner ℝ (b 2) w := by
  rw [← b.sum_inner_mul_inner, Fin.sum_univ_three]
  simp only [real_inner_comm]

/-- A unit vector is the last vector of some orthonormal basis. -/
theorem exists_basis_last {w : E3} (hw : ‖w‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 2 = w := by
  have ho : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict fun _ => w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases hi with rfl
    rcases hj with rfl
    simp [Set.domRestrict, hw]
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 2 (by simp)⟩

variable (b : OrthonormalBasis (Fin 3) ℝ E3)

/-- The horizontal part of a vector as a complex number. -/
@[expose] noncomputable def horiz (x : E3) : ℂ :=
  ((inner ℝ (b 0) x : ℝ) : ℂ) + ((inner ℝ (b 1) x : ℝ) : ℂ) * I

/-- The function whose winding number is followed. -/
@[expose] noncomputable def windFn (y₀ x y : E3) : ℂ :=
  horiz b y * conj (horiz b y₀) * ((‖x‖ + inner ℝ (b 2) x : ℝ) : ℂ)
    - horiz b y * ((‖y₀‖ + inner ℝ (b 2) y₀ : ℝ) : ℂ) * conj (horiz b x)
    - conj (horiz b y₀) * ((‖y‖ + inner ℝ (b 2) y : ℝ) : ℂ) * horiz b x
    + ((‖y‖ + inner ℝ (b 2) y : ℝ) : ℂ) * ((‖y₀‖ + inner ℝ (b 2) y₀ : ℝ) : ℂ)
      * ((‖x‖ - inner ℝ (b 2) x : ℝ) : ℂ)

theorem continuous_horiz : Continuous (horiz b) := by
  unfold horiz
  fun_prop

theorem norm_sq_coords (x : E3) :
    ‖x‖ ^ 2 = inner ℝ (b 0) x ^ 2 + inner ℝ (b 1) x ^ 2 + inner ℝ (b 2) x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coords b]
  ring

theorem horiz_mul_conj (x : E3) : horiz b x * conj (horiz b x) =
    ((‖x‖ + inner ℝ (b 2) x : ℝ) : ℂ) * ((‖x‖ - inner ℝ (b 2) x : ℝ) : ℂ) := by
  rw [Complex.mul_conj, horiz, Complex.normSq_add_mul_I, ← Complex.ofReal_mul]
  congr 1
  linear_combination -norm_sq_coords b x

theorem ext_coords {x y : E3} (h : ∀ i, inner ℝ (b i) x = inner ℝ (b i) y) : x = y := by
  refine b.repr.injective ?_
  ext i
  rw [b.repr_apply_apply, b.repr_apply_apply, h]

theorem horiz_ext {x y : E3} {c : ℝ} (h : horiz b x = c * horiz b y)
    (h2 : inner ℝ (b 2) x = c * inner ℝ (b 2) y) : x = c • y := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [horiz, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, zero_mul, sub_zero] at hre him
  refine ext_coords b fun i => ?_
  rw [real_inner_smul_right]
  fin_cases i
  · exact hre
  · exact him
  · exact h2

theorem horiz_two : horiz b (b 2) = 0 := by
  simp [horiz, b.inner_eq_zero (show (0 : Fin 3) ≠ 2 by decide),
    b.inner_eq_zero (show (1 : Fin 3) ≠ 2 by decide)]

theorem horiz_neg (x : E3) : horiz b (-x) = -horiz b x := by
  simp only [horiz, inner_neg_right, Complex.ofReal_neg]
  ring

/-- The height plus the norm is positive away from the lower half-axis. -/
theorem height_pos {y : E3} (hy : y ≠ 0) (h : ∀ c : ℝ, 0 < c → -b 2 ≠ c • y) :
    0 < ‖y‖ + inner ℝ (b 2) y := by
  have hy' := norm_pos_iff.2 hy
  have h1 : 0 ≤ ‖y‖ + inner ℝ (b 2) y := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm (b 2) y)
    rw [b.orthonormal.1 2, one_mul] at this
    linarith
  refine h1.lt_of_ne fun h0 => h ‖y‖⁻¹ (inv_pos.2 hy') ?_
  have h2 := horiz_mul_conj b y
  rw [← h0, Complex.ofReal_zero, zero_mul, Complex.mul_conj, Complex.ofReal_eq_zero,
    Complex.normSq_eq_zero] at h2
  refine horiz_ext b ?_ ?_
  · rw [horiz_neg, horiz_two, h2]; simp
  · rw [inner_neg_right, b.inner_eq_one, show inner ℝ (b 2) y = -‖y‖ by linarith]
    field_simp

theorem mul_windFn (y₀ x y : E3) : ((‖x‖ + inner ℝ (b 2) x : ℝ) : ℂ) * windFn b y₀ x y =
    (horiz b y * ((‖x‖ + inner ℝ (b 2) x : ℝ) : ℂ)
      - ((‖y‖ + inner ℝ (b 2) y : ℝ) : ℂ) * horiz b x) *
    conj (horiz b y₀ * ((‖x‖ + inner ℝ (b 2) x : ℝ) : ℂ)
      - ((‖y₀‖ + inner ℝ (b 2) y₀ : ℝ) : ℂ) * horiz b x) := by
  simp only [map_sub, map_mul, Complex.conj_ofReal, windFn]
  linear_combination -((‖y‖ + inner ℝ (b 2) y : ℝ) : ℂ) * ((‖y₀‖ + inner ℝ (b 2) y₀ : ℝ) : ℂ) *
    horiz_mul_conj b x

theorem stereo_inj {x y : E3} (hx : 0 < ‖x‖ + inner ℝ (b 2) x) (hy : 0 < ‖y‖ + inner ℝ (b 2) y)
    (h : horiz b y * ((‖x‖ + inner ℝ (b 2) x : ℝ) : ℂ)
      - ((‖y‖ + inner ℝ (b 2) y : ℝ) : ℂ) * horiz b x = 0) :
    ∃ c : ℝ, 0 < c ∧ x = c • y := by
  set X := ‖x‖ + inner ℝ (b 2) x with hX
  set Y := ‖y‖ + inner ℝ (b 2) y with hY
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h1 : horiz b x = ((X / Y : ℝ) : ℂ) * horiz b y := by
    push_cast
    field_simp
    linear_combination -h
  have h2 : X * (‖x‖ - inner ℝ (b 2) x) = (X / Y) ^ 2 * (Y * (‖y‖ - inner ℝ (b 2) y)) := by
    have e := horiz_mul_conj b x
    rw [h1, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, horiz_mul_conj, ← hX, ← hY] at e
    have e' : (((X / Y) * (X / Y) * (Y * (‖y‖ - inner ℝ (b 2) y)) : ℝ) : ℂ) =
        ((X * (‖x‖ - inner ℝ (b 2) x) : ℝ) : ℂ) := by
      push_cast
      push_cast at e
      exact e
    have := Complex.ofReal_injective e'
    rw [← this]
    ring
  have h3 : ‖x‖ - inner ℝ (b 2) x = X / Y * (‖y‖ - inner ℝ (b 2) y) := by
    have : X * (‖x‖ - inner ℝ (b 2) x) = X * (X / Y * (‖y‖ - inner ℝ (b 2) y)) := by
      rw [h2]; field_simp
    exact mul_left_cancel₀ hx.ne' this
  refine ⟨X / Y, by positivity, horiz_ext b h1 ?_⟩
  have h4 : X = X / Y * Y := by field_simp
  nlinarith [h3, h4, hX, hY]

theorem windFn_ne_zero {y₀ x y : E3} (hx : x ≠ 0) (hy : 0 < ‖y‖ + inner ℝ (b 2) y)
    (hy₀ : 0 < ‖y₀‖ + inner ℝ (b 2) y₀) (h : ∀ c : ℝ, 0 < c → x ≠ c • y)
    (h₀ : ∀ c : ℝ, 0 < c → x ≠ c • y₀) : windFn b y₀ x y ≠ 0 := by
  intro h0
  have hx' := norm_pos_iff.2 hx
  have h1 : 0 ≤ ‖x‖ + inner ℝ (b 2) x := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm (b 2) x)
    rw [b.orthonormal.1 2, one_mul] at this
    linarith
  rcases h1.eq_or_lt with h1 | h1
  · have h2 := horiz_mul_conj b x
    rw [← h1, Complex.ofReal_zero, zero_mul, Complex.mul_conj, Complex.ofReal_eq_zero,
      Complex.normSq_eq_zero] at h2
    rw [windFn, h2, ← h1, show inner ℝ (b 2) x = -‖x‖ by linarith] at h0
    simp only [map_zero, Complex.ofReal_zero, mul_zero, sub_zero, zero_add, mul_eq_zero,
      Complex.ofReal_eq_zero] at h0
    rcases h0 with (h0 | h0) | h0
    · exact hy.ne' h0
    · exact hy₀.ne' h0
    · linarith
  · have h2 := mul_windFn b y₀ x y
    rw [h0, mul_zero, eq_comm, mul_eq_zero, map_eq_zero] at h2
    rcases h2 with h2 | h2
    · obtain ⟨c, hc, h3⟩ := stereo_inj b h1 hy h2
      exact h c hc h3
    · obtain ⟨c, hc, h3⟩ := stereo_inj b h1 hy₀ h2
      exact h₀ c hc h3

theorem continuous_windFn (y₀ : E3) : Continuous fun e : E3 × E3 => windFn b y₀ e.1 e.2 := by
  have := continuous_horiz b
  unfold windFn
  fun_prop

/-- Let `F` be a continuous nowhere zero complex function on the plane with `F (s, 2k) = F (s, 0)`
for all `s`. If its values on the line `s = 0` change sign under translation by `k`, its values on
the line `s = 1` cannot all be positive real numbers. -/
theorem no_winding {F : ℝ × ℝ → ℂ} (hF : Continuous F) (hF0 : ∀ e, F e ≠ 0) {k : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t, 0 < g t) (hgc : Continuous g) (hg2 : g (0 + k + k) = g 0)
    (per : ∀ s, F (s, 0 + k + k) = F (s, 0)) (hlow : ∀ t, F (1, t) = ((g t : ℝ) : ℂ))
    (hup : ∀ t, F (0, t + k) = -F (0, t)) : False := by
  obtain ⟨L, hL, hexp⟩ := exists_log_univ hF hF0
  have e1 : L (0, 0 + k + k) - L (0, 0) = L (1, 0 + k + k) - L (1, 0) :=
    sub_const_of_exp_eq (S := Set.univ) (f := fun s => L (s, 0 + k + k)) (g := fun s => L (s, 0))
      isPreconnected_univ (by fun_prop) (by fun_prop)
      (fun s _ => by rw [hexp, hexp, per]) (Set.mem_univ _) (Set.mem_univ _)
  have e2 : L (1, 0 + k + k) - L (1, 0) = 0 := by
    have hc : Continuous fun t => ((Real.log (g t) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hgc.log fun t => (hg t).ne')
    have := sub_const_of_exp_eq (S := Set.univ) (f := fun t => L (1, t))
      (g := fun t => ((Real.log (g t) : ℝ) : ℂ)) isPreconnected_univ (by fun_prop) hc.continuousOn
      (fun t _ => by rw [hexp, hlow, ← Complex.ofReal_exp, Real.exp_log (hg t)])
      (Set.mem_univ (0 + k + k)) (Set.mem_univ 0)
    simp only [hg2] at this
    linear_combination this
  have e3 : L (0, 0 + k + k) - L (0, 0 + k) = L (0, 0 + k) - L (0, 0) := by
    have := sub_const_of_exp_eq (S := Set.univ) (f := fun t => L (0, t + k))
      (g := fun t => L (0, t) + Real.pi * I) isPreconnected_univ (by fun_prop) (by fun_prop)
      (fun t _ => by rw [hexp, hup, Complex.exp_add, hexp, Complex.exp_pi_mul_I, mul_neg_one])
      (Set.mem_univ (0 + k)) (Set.mem_univ 0)
    linear_combination this
  have e4 : L (0, 0 + k) = L (0, 0) := by
    linear_combination (1 / 2 : ℂ) * (e1 + e2 - e3)
  have h1 := hexp (0, 0 + k)
  rw [e4, hexp, hup] at h1
  exact hF0 (0, 0) (by linear_combination (1 / 2 : ℂ) * h1)

theorem windFn_low (y₀ y : E3) : windFn b y₀ (-b 2) y =
    (((‖y‖ + inner ℝ (b 2) y) * (‖y₀‖ + inner ℝ (b 2) y₀) * 2 : ℝ) : ℂ) := by
  simp only [windFn, horiz_neg, horiz_two, norm_neg, b.orthonormal.1 2, inner_neg_right,
    b.inner_eq_one, neg_zero, map_zero, mul_zero, add_neg_cancel, Complex.ofReal_zero, sub_zero,
    zero_add, sub_neg_eq_add]
  push_cast
  ring

theorem windFn_up (y₀ y : E3) : windFn b y₀ (b 2) y = horiz b y * conj (horiz b y₀) * 2 := by
  simp only [windFn, horiz_two, b.orthonormal.1 2, b.inner_eq_one, map_zero, mul_zero,
    sub_self, Complex.ofReal_zero, sub_zero, add_zero]
  norm_num

/-- A path as a function on the line. -/
theorem exists_path_of_joinedIn {X : Type} [TopologicalSpace X] {s : Set X} {x y : X}
    (h : JoinedIn s x y) :
    ∃ γ : ℝ → X, Continuous γ ∧ (∀ t, γ t ∈ s) ∧ γ 0 = x ∧ γ 1 = y :=
  ⟨h.somePath.extend, h.somePath.continuous_extend, fun _ => h.somePath_mem _,
    h.somePath.extend_zero, h.somePath.extend_one⟩

theorem no_path {Q γ : ℝ → E3} (hQ : Continuous Q) (ho : ∀ t, Q (t + 1) = -Q t)
    (hγ : Continuous γ) (hγm : ∀ s, γ s ∈ OffCone Q)
    (hγ0 : γ 0 = b 2) (hγ1 : γ 1 = -b 2) (hpos : ∀ t, 0 < ‖Q t‖ + inner ℝ (b 2) (Q t)) :
    False := by
  have hF : Continuous fun e : ℝ × ℝ => windFn b (Q 0) (γ e.1) (Q e.2) :=
    (continuous_windFn b (Q 0)).comp
      (f := fun e : ℝ × ℝ => (γ e.1, Q e.2)) (by fun_prop)
  have hF0 : ∀ e : ℝ × ℝ, windFn b (Q 0) (γ e.1) (Q e.2) ≠ 0 := fun e =>
    windFn_ne_zero b (hγm e.1).1 (hpos _) (hpos _) ((hγm e.1).2 e.2) ((hγm e.1).2 0)
  have hg : ∀ t, 0 < (‖Q t‖ + inner ℝ (b 2) (Q t)) * (‖Q 0‖ + inner ℝ (b 2) (Q 0)) * 2 :=
    fun t => mul_pos (mul_pos (hpos t) (hpos 0)) two_pos
  refine no_winding hF hF0 (k := 1) hg (by fun_prop) ?_ ?_ ?_ ?_
  · simp only [ho, neg_neg]
  · intro s
    simp only [ho, neg_neg]
  · intro t
    simp only [hγ1]
    exact windFn_low b _ _
  · intro t
    simp only [hγ0, windFn_up, ho, horiz_neg]
    ring

/-- Opposite points of the sphere are not joined off a path that reaches the opposite point after
each unit of time. -/
theorem not_joinedIn_neg {Γ : ℝ → S2} (hΓ : Continuous Γ) (ho : ∀ t, Γ (t + 1) = -Γ t) (x : S2) :
    ¬ JoinedIn (range Γ)ᶜ x (-x) := by
  intro hJ
  obtain ⟨γ, hγ, hγm, hγ0, hγ1⟩ := exists_path_of_joinedIn hJ
  obtain ⟨b, hb⟩ := exists_basis_last (norm_S2 x)
  have off : ∀ y : S2, y ∈ (range Γ)ᶜ → (y : E3) ∈ OffCone fun t => (Γ t : E3) := by
    intro y hy
    refine ⟨fun h0 => ?_, fun t c hc h => hy ⟨t, ?_⟩⟩
    · have := norm_S2 y
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    · have h1 := congrArg norm h
      rw [norm_smul, norm_S2, norm_S2, mul_one, Real.norm_of_nonneg hc.le] at h1
      rw [← h1, one_smul] at h
      exact Subtype.ext h.symm
  refine no_path b (Q := fun t => (Γ t : E3)) (γ := fun s => (γ s : E3)) (by fun_prop)
    (fun t => by rw [ho]; rfl) (by fun_prop) (fun s => off _ (hγm s)) (by rw [hγ0, hb])
    (by rw [hγ1, hb]; rfl) fun t => height_pos b ?_ fun c hc => ?_
  · intro h0
    have := norm_S2 (Γ t)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · rw [hb]
    exact (off _ hJ.target_mem).2 t c hc

end ThreeVertexLineCoverPseudolineArrangements
