/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVertexLineCoverPseudolineArrangements.Lines
public import ThreeVertexLineCoverPseudolineArrangements.LogLift
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting a pseudoline to the sphere

A simple closed curve in the projective plane lifts to a path on the sphere. If another simple
closed curve meets it in one point and crosses it there, one turn along the curve leads to the
opposite point of the sphere. Otherwise the lifts would be closed curves in the plane that
cross in one point only.
-/

public section

open Set Topology

namespace ThreeVertexLineCoverPseudolineArrangements

/-! ## The covering of the projective plane by the sphere -/

/-- The two units of the integers act on the sphere by `x ↦ x` and `x ↦ -x`. -/
@[expose, instance_reducible] noncomputable def signAction : MulAction ℤˣ S2 where
  smul g x := ⟨((g : ℤ) : ℝ) • (x : E3), by
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp⟩
  one_smul x := Subtype.ext (by change (((1 : ℤˣ) : ℤ) : ℝ) • (x : E3) = x; simp)
  mul_smul g h x := Subtype.ext (by
    change (((g * h : ℤˣ) : ℤ) : ℝ) • (x : E3) = ((g : ℤ) : ℝ) • ((h : ℤ) : ℝ) • (x : E3)
    rw [smul_smul]
    push_cast
    rfl)

theorem S2_ne_neg (x : S2) : x ≠ -x := by
  intro h
  have h1 : (x : E3) = -(x : E3) := congrArg Subtype.val h
  have h2 : (x : E3) = 0 := by
    linear_combination (norm := module) (1 / 2 : ℝ) • h1
  have h3 := norm_S2 x
  rw [h2, norm_zero] at h3
  exact zero_ne_one h3

theorem isCoveringMap_toRP2 : IsCoveringMap toRP2 := by
  let := signAction
  have h1 : ∀ x : S2, (1 : ℤˣ) • x = x := one_smul _
  have hm : ∀ x : S2, (-1 : ℤˣ) • x = -x := fun x => Subtype.ext (by
    change (((-1 : ℤˣ) : ℤ) : ℝ) • (x : E3) = -(x : E3)
    simp)
  suffices h : IsQuotientCoveringMap toRP2 ℤˣ from h.isCoveringMap
  refine { toIsQuotientMap := isQuotientMap_toRP2, continuous_const_smul := ?_,
           apply_eq_iff_mem_orbit := ?_, disjoint := ?_ }
  · intro g
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp only [h1]; exact continuous_id
    · simp only [hm]; exact continuous_neg
  · intro x y
    rw [toRP2_eq_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro (h | h)
      · exact ⟨1, by rw [h1, h]⟩
      · exact ⟨-1, by rw [hm, h]⟩
    · rintro ⟨g, hg⟩
      rcases Int.units_eq_one_or g with rfl | rfl
      · exact Or.inl (by rw [← hg, h1])
      · exact Or.inr (by rw [← hg, hm])
  · intro x
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, fun g hg => ?_⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · exfalso
      obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hg
      simp only [hm] at hy'
      rw [Metric.mem_ball] at hy hy'
      have h2 : dist (-y) y = 2 := by
        rw [Subtype.dist_eq, dist_eq_norm]
        change ‖-(y : E3) - y‖ = 2
        rw [show -(y : E3) - y = (-2 : ℝ) • (y : E3) by module, norm_smul, norm_S2]
        norm_num
      have := dist_triangle_right (-y) y x
      linarith

/-! ## Lifts of closed curves -/

/-- `Γ` runs along the lift of the closed curve `L`; one turn along `L` has length `1`. -/
structure IsLift (L : Set RP2) (Γ : ℝ → S2) : Prop where
  continuous : Continuous Γ
  inj : ∀ s t, toRP2 (Γ s) = toRP2 (Γ t) → ∃ m : ℤ, s = t + m
  per : ∀ s, toRP2 (Γ (s + 1)) = toRP2 (Γ s)
  mem : ∀ x : S2, toRP2 x ∈ L ↔ ∃ s, toRP2 x = toRP2 (Γ s)

theorem IsSimpleClosedCurve.exists_lift {L : Set RP2} (hL : IsSimpleClosedCurve L) :
    ∃ Γ, IsLift L Γ := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hL
  let f : C(ℝ, RP2) := ⟨fun t => γ (Circle.exp (2 * Real.pi * t)), by fun_prop⟩
  obtain ⟨e, he⟩ := toRP2_surjective (f 0)
  obtain ⟨Γ, ⟨-, hΓ⟩, -⟩ := isCoveringMap_toRP2.existsUnique_continuousMap_lifts f 0 e he
  have h : ∀ t, toRP2 (Γ t) = γ (Circle.exp (2 * Real.pi * t)) := fun t => congrFun hΓ t
  have hπ := Real.pi_pos
  refine ⟨Γ, Γ.continuous, fun s t hst => ?_, fun s => ?_, fun x => ?_⟩
  · rw [h, h] at hst
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj hst)
    refine ⟨m, mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) ?_⟩
    linear_combination hm
  · rw [h, h]
    congr 1
    exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  · constructor
    · rintro ⟨z, hz⟩
      obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      refine ⟨a / (2 * Real.pi), ?_⟩
      rw [h, ← hz]
      congr 2
      field_simp
    · rintro ⟨s, hs⟩
      rw [hs, h]
      exact ⟨_, rfl⟩

namespace IsLift

variable {L : Set RP2} {Γ : ℝ → S2} (hΓ : IsLift L Γ)
include hΓ

theorem translate (s₀ : ℝ) : IsLift L fun s => Γ (s₀ + s) where
  continuous := hΓ.continuous.comp (by fun_prop)
  inj s t h := by
    obtain ⟨m, hm⟩ := hΓ.inj _ _ h
    exact ⟨m, by linarith⟩
  per s := by rw [← add_assoc]; exact hΓ.per _
  mem x := by
    rw [hΓ.mem]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨s - s₀, by rw [add_sub_cancel]; exact hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨_, hs⟩

theorem neg : IsLift L fun s => -Γ s where
  continuous := hΓ.continuous.neg
  inj s t h := by
    rw [toRP2_neg, toRP2_neg] at h
    exact hΓ.inj _ _ h
  per s := by rw [toRP2_neg, toRP2_neg]; exact hΓ.per s
  mem x := by simp only [toRP2_neg]; exact hΓ.mem x

theorem mem_curve (s : ℝ) : toRP2 (Γ s) ∈ L := (hΓ.mem _).2 ⟨s, rfl⟩

/-- One turn either closes the lift or leads to the opposite point. -/
theorem periodic_or_antiperiodic :
    Function.Periodic Γ 1 ∨ Function.Antiperiodic Γ 1 := by
  let A : Set ℝ := {s | Γ (s + 1) = Γ s}
  let B : Set ℝ := {s | Γ (s + 1) = -Γ s}
  have hc := hΓ.continuous
  have hA : IsClosed A := isClosed_eq (hc.comp (by fun_prop)) hc
  have hB : IsClosed B := isClosed_eq (hc.comp (by fun_prop)) hc.neg
  have hAB : Aᶜ = B := by
    ext s
    constructor
    · intro h
      exact (toRP2_eq_iff.1 (hΓ.per s)).resolve_left h
    · intro h h'
      exact S2_ne_neg (Γ s) (h'.symm.trans h)
  have hcl : IsClopen A := ⟨hA, isClosed_compl_iff.1 (by rwa [hAB])⟩
  rcases isClopen_iff.1 hcl with h | h
  · refine Or.inr fun s => ?_
    change s ∈ B
    rw [← hAB, h]
    exact fun h => h
  · refine Or.inl fun s => ?_
    change s ∈ A
    rw [h]
    exact mem_univ s

/-- Near `Γ 0` the points of the curve have a continuous parameter close to `0`. -/
theorem local_param : ∃ U ∈ 𝓝 (Γ 0), ∃ τ : S2 → ℝ, ContinuousOn τ {x | x ∈ U ∧ toRP2 x ∈ L} ∧
    ∀ x ∈ U, toRP2 x ∈ L → Γ (τ x) = x ∧ |τ x| < 1 := by
  have hc := hΓ.continuous
  let I : Set ℝ := Icc (-1 / 4) (1 / 4)
  let J : Set ℝ := Icc (1 / 4) (3 / 4)
  have cI : ∀ C : Set ℝ, IsClosed C → IsClosed (Γ '' (I ∩ C)) := fun C hC =>
    ((isCompact_Icc.inter_right hC).image hc).isClosed
  have cN : IsClosed (((fun s => -Γ s) '' I) ∪ (Γ '' J ∪ (fun s => -Γ s) '' J)) :=
    (isCompact_Icc.image hc.neg).isClosed.union
      ((isCompact_Icc.image hc).isClosed.union (isCompact_Icc.image hc.neg).isClosed)
  have hinjI : InjOn Γ I := by
    intro s hs t ht h
    obtain ⟨m, hm⟩ := hΓ.inj s t (by rw [h])
    have h1 : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h2 : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
    have h3 : m = 0 := by
      have : m < 1 := by exact_mod_cast h1
      have : -1 < m := by exact_mod_cast h2
      omega
    rw [hm, h3, Int.cast_zero, add_zero]
  have key : ∀ x, x ∈ (((fun s => -Γ s) '' I) ∪ (Γ '' J ∪ (fun s => -Γ s) '' J))ᶜ →
      toRP2 x ∈ L → x ∈ Γ '' I := by
    intro x hx hxL
    obtain ⟨s, hs⟩ := (hΓ.mem x).1 hxL
    have hshift : ∀ (m : ℤ) (s : ℝ), toRP2 (Γ (s + m)) = toRP2 (Γ s) := by
      intro m
      have : Function.Periodic (fun s => toRP2 (Γ s)) 1 := hΓ.per
      intro s
      have := this.int_mul m s
      simpa using this
    have h1 := Int.floor_le (s + 1 / 4)
    have h2 := Int.lt_floor_add_one (s + 1 / 4)
    have h3 : toRP2 x = toRP2 (Γ (s - ⌊s + 1 / 4⌋)) := by
      rw [hs, ← hshift ⌊s + 1 / 4⌋ (s - ⌊s + 1 / 4⌋), sub_add_cancel]
    set r := s - ⌊s + 1 / 4⌋ with hr
    rcases le_total r (1 / 4) with h4 | h4
    · have hrI : r ∈ I := ⟨by linarith, h4⟩
      rcases toRP2_eq_iff.1 h3 with h | h
      · exact ⟨r, hrI, h.symm⟩
      · exact absurd (Or.inl ⟨r, hrI, h.symm⟩) hx
    · have hrJ : r ∈ J := ⟨h4, by linarith⟩
      rcases toRP2_eq_iff.1 h3 with h | h
      · exact absurd (Or.inr (Or.inl ⟨r, hrJ, h.symm⟩)) hx
      · exact absurd (Or.inr (Or.inr ⟨r, hrJ, h.symm⟩)) hx
  have h0 : Γ 0 ∈ (((fun s => -Γ s) '' I) ∪ (Γ '' J ∪ (fun s => -Γ s) '' J))ᶜ := by
    have noJ : ∀ s ∈ J, toRP2 (Γ s) ≠ toRP2 (Γ 0) := by
      intro s hs h
      obtain ⟨m, hm⟩ := hΓ.inj _ _ h
      have h1 : (0 : ℝ) < m := by linarith [hs.1]
      have h2 : (m : ℝ) < 1 := by linarith [hs.2]
      have : 0 < m := by exact_mod_cast h1
      have : m < 1 := by exact_mod_cast h2
      omega
    rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · have h' : -Γ s = Γ 0 := h
      obtain ⟨m, hm⟩ := hΓ.inj s 0 (by rw [← h', toRP2_neg])
      have h1 : (-1 : ℝ) < m := by linarith [hs.1]
      have h2 : (m : ℝ) < 1 := by linarith [hs.2]
      have h3 : m = 0 := by
        have : m < 1 := by exact_mod_cast h2
        have : -1 < m := by exact_mod_cast h1
        omega
      rw [hm, h3, Int.cast_zero, add_zero] at h'
      exact S2_ne_neg _ h'.symm
    · exact noJ s hs (by rw [h])
    · exact noJ s hs (by rw [← h]; exact (toRP2_neg _).symm)
  refine ⟨_, cN.isOpen_compl.mem_nhds h0, Function.invFunOn Γ I, ?_, fun x hx hxL => ?_⟩
  · refine ContinuousOn.mono (s := Γ '' I) ?_ fun x hx => key x hx.1 hx.2
    rw [continuousOn_iff_isClosed]
    refine fun C hC => ⟨_, cI C hC, ?_⟩
    ext x
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨⟨_, ⟨Function.invFunOn_mem hx, h⟩, Function.invFunOn_eq hx⟩, hx⟩
    · rintro ⟨⟨s, ⟨hs, hsC⟩, rfl⟩, hx⟩
      refine ⟨?_, hx⟩
      change Function.invFunOn Γ I (Γ s) ∈ C
      rwa [hinjI (Function.invFunOn_mem hx) hs (Function.invFunOn_eq hx)]
  · have h := key x hx hxL
    refine ⟨Function.invFunOn_eq h, ?_⟩
    have h1 : Function.invFunOn Γ I x ∈ I := Function.invFunOn_mem h
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2]

end IsLift

/-- The sphere without a point is the complex plane. -/
theorem exists_planar_chart (N : S2) :
    ∃ F : OpenPartialHomeomorph S2 ℂ, F.source = {N}ᶜ ∧ F.target = univ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  refine ⟨(stereographic' 2 N).transHomeomorph
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, ?_, ?_⟩
  · simp
  · simp

/-- Two closed lifts do not cross in exactly one point of the sphere. -/
theorem no_closed_lift {L L' : Set RP2} {Γ Δ : ℝ → S2} (hΓ : IsLift L Γ) (hΔ : IsLift L' Δ)
    (pΓ : ∀ s, Γ (s + 1) = Γ s) {b : ℝ} (hb : 1 ≤ b) (pΔ : ∀ t, Δ (t + b) = Δ t)
    (h0 : Δ 0 = Γ 0)
    (hcoin : ∀ s t, Γ s = Δ t → (∃ m : ℤ, s = m) ∧ ∃ k : ℤ, t = k * b)
    (E : OpenPartialHomeomorph S2 (ℝ × ℝ)) (hq : Γ 0 ∈ E.source) (hE0 : E (Γ 0) = 0)
    (hE : ∀ x ∈ E.source, (toRP2 x ∈ L ↔ (E x).2 = 0) ∧ (toRP2 x ∈ L' ↔ (E x).1 = 0)) :
    False := by
  obtain ⟨ε, hε, hεt⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ ((ε, ε) : ℝ × ℝ) ∈ E.target := by
    have h1 : E.target ∈ 𝓝 (0 : ℝ × ℝ) := E.open_target.mem_nhds (hE0 ▸ E.map_source hq)
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨r / 2, by positivity, hrs ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_self, Real.norm_of_nonneg
      (by positivity)]
    linarith
  set N := E.symm (ε, ε) with hN
  have hNs : N ∈ E.source := E.map_target hεt
  have hEN : E N = (ε, ε) := E.right_inv hεt
  obtain ⟨F, hFs, hFt⟩ := exists_planar_chart N
  have sΓ : ∀ s, Γ s ∈ F.source := fun s => by
    rw [hFs]
    intro h
    have h1 := (hE N hNs).1.1 (by rw [← mem_singleton_iff.1 h]; exact hΓ.mem_curve s)
    rw [hEN] at h1
    exact hε h1
  have sΔ : ∀ s, Δ s ∈ F.source := fun s => by
    rw [hFs]
    intro h
    have h1 := (hE N hNs).2.1 (by rw [← mem_singleton_iff.1 h]; exact hΔ.mem_curve s)
    rw [hEN] at h1
    exact hε h1
  have tz : ∀ z, z ∈ F.target := fun z => by rw [hFt]; exact mem_univ z
  have csymm : Continuous F.symm := by
    rw [← continuousOn_univ, ← hFt]
    exact F.continuousOn_symm
  obtain ⟨U, hU, τ, hτc, hτ⟩ := hΓ.local_param
  obtain ⟨U', hU', τ', hτc', hτ'⟩ := hΔ.local_param
  rw [h0] at hU'
  have hback : F.symm (F (Γ 0)) = Γ 0 := F.left_inv (sΓ 0)
  have hW : F.symm ⁻¹' (U ∩ U' ∩ E.source) ∈ 𝓝 (F (Γ 0)) := by
    refine csymm.continuousAt.preimage_mem_nhds ?_
    rw [hback]
    exact Filter.inter_mem (Filter.inter_mem hU hU') (E.open_source.mem_nhds hq)
  have on1 : ∀ z ∈ F.symm ⁻¹' (U ∩ U' ∩ E.source), (E (F.symm z)).2 = 0 → toRP2 (F.symm z) ∈ L :=
    fun z hz h => (hE _ hz.2).1.2 h
  have on2 : ∀ z ∈ F.symm ⁻¹' (U ∩ U' ∩ E.source), (E (F.symm z)).1 = 0 → toRP2 (F.symm z) ∈ L' :=
    fun z hz h => (hE _ hz.2).2.2 h
  refine no_single_crossing (G := fun s => F (Γ s)) (D := fun t => F (Δ t))
    (F.continuousOn.comp_continuous hΓ.continuous sΓ)
    (F.continuousOn.comp_continuous hΔ.continuous sΔ) one_pos (by linarith)
    (fun s => by simp only [pΓ]) (fun t => by simp only [pΔ]) (fun s t h => ?_)
    (F.symm.trans E) (q := F (Γ 0)) ?_ ?_ rfl (by simp only [h0]) hW
    (τ := fun z => τ (F.symm z)) (τ' := fun z => τ' (F.symm z)) ?_ ?_ ?_ ?_
  · simpa using hcoin s t (F.injOn (sΓ s) (sΔ t) h)
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨tz _, ?_⟩
    rw [mem_preimage, hback]
    exact hq
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hback, hE0]
  · exact hτc.comp csymm.continuousOn fun z hz => ⟨hz.1.1.1, on1 z hz.1 hz.2⟩
  · intro z hz h
    obtain ⟨h1, h2⟩ := hτ _ hz.1.1 (on1 z hz h)
    exact ⟨by simp only [h1]; exact F.right_inv (tz z), h2⟩
  · exact hτc'.comp csymm.continuousOn fun z hz => ⟨hz.1.1.2, on2 z hz.1 hz.2⟩
  · intro z hz h
    obtain ⟨h1, h2⟩ := hτ' _ hz.1.2 (on2 z hz h)
    exact ⟨by simp only [h1]; exact F.right_inv (tz z), h2.trans_le hb⟩

/-- If two simple closed curves `L` and `L'` meet in one point only and cross there, one turn along
`L` takes its lift to the opposite point of the sphere. So the lift closes after two turns, not
after one. -/
theorem IsLift.antiperiodic {L L' : Set RP2} {Γ Δ : ℝ → S2} (hΓ : IsLift L Γ) (hΔ : IsLift L' Δ)
    {p : RP2} (hp : L ∩ L' = {p}) (hx : CrossAt L L' p) : Function.Antiperiodic Γ 1 := by
  refine hΓ.periodic_or_antiperiodic.resolve_left fun pΓ => ?_
  have hpL : p ∈ L ∩ L' := by rw [hp]; exact mem_singleton p
  obtain ⟨q, rfl⟩ := toRP2_surjective p
  obtain ⟨s₀, hs₀⟩ := (hΓ.mem q).1 hpL.1
  obtain ⟨t₀, ht₀⟩ := (hΔ.mem q).1 hpL.2
  have hΓ' := hΓ.translate s₀
  have pΓ' : ∀ s, Γ (s₀ + (s + 1)) = Γ (s₀ + s) := fun s => by rw [← add_assoc, pΓ]
  -- a lift of the second curve through the same point
  obtain ⟨Δ', hΔ', h0⟩ : ∃ Δ', IsLift L' Δ' ∧ Δ' 0 = Γ (s₀ + 0) := by
    rw [add_zero]
    rcases toRP2_eq_iff.1 (ht₀.symm.trans hs₀) with h | h
    · exact ⟨_, hΔ.translate t₀, by rw [add_zero]; exact h⟩
    · exact ⟨_, (hΔ.translate t₀).neg, by rw [add_zero, h, neg_neg]⟩
  obtain ⟨e, he, he0, hechart⟩ := hx
  obtain ⟨f, hf, hfe⟩ := isCoveringMap_toRP2.isLocalHomeomorph (Γ (s₀ + 0))
  have hq0 : toRP2 (Γ (s₀ + 0)) = toRP2 q := by rw [add_zero, hs₀]
  have coin : ∀ s t, Γ (s₀ + s) = Δ' t → (∃ m : ℤ, s = m) ∧ ∃ k : ℤ, t = k := by
    intro s t h
    have h1 : toRP2 (Γ (s₀ + s)) = toRP2 q := by
      have : toRP2 (Γ (s₀ + s)) ∈ L ∩ L' :=
        ⟨hΓ.mem_curve _, by rw [h]; exact hΔ'.mem_curve _⟩
      rwa [hp] at this
    obtain ⟨m, hm⟩ := hΓ'.inj s 0 (h1.trans hq0.symm)
    obtain ⟨k, hk⟩ := hΔ'.inj t 0 (by rw [h0, hq0, ← h1, h])
    exact ⟨⟨m, by rw [hm, zero_add]⟩, ⟨k, by rw [hk, zero_add]⟩⟩
  have fin : ∀ b : ℝ, 1 ≤ b → (∀ t, Δ' (t + b) = Δ' t) →
      (∀ s t, Γ (s₀ + s) = Δ' t → (∃ m : ℤ, s = m) ∧ ∃ k : ℤ, t = k * b) → False := by
    intro b hb pb hco
    have hsrc : ∀ x, x ∈ (f.trans e).source → toRP2 x ∈ e.source ∧ (f.trans e) x = e (toRP2 x) := by
      intro x hx
      rw [OpenPartialHomeomorph.trans_source] at hx
      rw [hfe]
      exact ⟨hx.2, rfl⟩
    have hsrc0 : Γ (s₀ + 0) ∈ (f.trans e).source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨hf, ?_⟩
      rw [mem_preimage, ← hfe, hq0]
      exact he
    refine no_closed_lift hΓ' hΔ' pΓ' hb pb h0 hco (f.trans e) hsrc0 ?_ fun x hx => ?_
    · rw [(hsrc _ hsrc0).2, hq0, he0]; rfl
    · rw [(hsrc x hx).2]
      exact hechart _ (hsrc x hx).1
  rcases hΔ'.periodic_or_antiperiodic with h | h
  · exact fin 1 le_rfl h fun s t hst => by simpa using coin s t hst
  · refine fin 2 one_le_two (fun t => ?_) fun s t hst => ?_
    · rw [← one_add_one_eq_two, ← add_assoc, h, h, neg_neg]
    · obtain ⟨⟨m, rfl⟩, k, rfl⟩ := coin s t hst
      refine ⟨⟨m, rfl⟩, ?_⟩
      obtain ⟨c, hc | hc⟩ := Int.even_or_odd' k
      · exact ⟨c, by rw [hc]; push_cast; ring⟩
      · exfalso
        have h2 : Function.Periodic Δ' 2 := fun t => by
          rw [← one_add_one_eq_two, ← add_assoc, h, h, neg_neg]
        have h3 : Δ' (k : ℝ) = -Δ' 0 := by
          have := h2.int_mul c 1
          rw [show (k : ℝ) = 1 + c * 2 by rw [hc]; push_cast; ring, this, ← h 0, zero_add]
        have h4 : Γ (s₀ + m) = Γ (s₀ + 0) := by
          have h5 : Function.Periodic (fun s => Γ (s₀ + s)) 1 := pΓ'
          have := h5.int_mul m 0
          simpa using this
        rw [h4, h3, ← h0] at hst
        exact S2_ne_neg _ hst

namespace PseudolineArrangement

variable {n : ℕ} (A : PseudolineArrangement n)

/-- Every curve of an arrangement of at least two pseudolines is the image of a path on the
sphere that reaches the opposite point after one turn. -/
theorem exists_lift (hn : 2 ≤ n) (i : Fin n) : ∃ Γ : ℝ → S2, Continuous Γ ∧
    (∀ t, Γ (t + 1) = -Γ t) ∧ (∀ s t, toRP2 (Γ s) = toRP2 (Γ t) → ∃ m : ℤ, s = t + m) ∧
      ∀ x : S2, toRP2 x ∈ A.curve i ↔ x ∈ range Γ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨Γ, hΓ⟩ := (A.isPseudoline i).1.exists_lift
  obtain ⟨Δ, hΔ⟩ := (A.isPseudoline j).1.exists_lift
  obtain ⟨p, hp, hx⟩ := A.cross i j hj.symm
  have ha := hΓ.antiperiodic hΔ hp hx
  refine ⟨Γ, hΓ.continuous, ha, hΓ.inj, fun x => ?_⟩
  rw [hΓ.mem]
  constructor
  · rintro ⟨s, hs⟩
    rcases toRP2_eq_iff.1 hs with h | h
    · exact ⟨s, h.symm⟩
    · exact ⟨s + 1, by rw [ha, h]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl⟩

end PseudolineArrangement

end ThreeVertexLineCoverPseudolineArrangements
