/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous logarithms and closed curves that cross once

`no_single_crossing`: two simple closed curves in the plane cannot meet in one point only and
cross there. The proof follows a continuous logarithm of the difference of the two curves around the
torus of parameters.
-/

public section

namespace ThreeVertexLineCoverPseudolineArrangements

open Set Filter Topology Complex

/-- A continuous function with `exp (f x) = 1` is constant on a connected set. -/
theorem const_of_exp_eq_one {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f : X → ℂ} (hf : ContinuousOn f S) (h1 : ∀ x ∈ S, exp (f x) = 1) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : f x = f y := by
  have hn : ∀ x ∈ S, ∃ n : ℤ, f x = n * (2 * Real.pi * I) := fun x hx =>
    exp_eq_one_iff.1 (h1 x hx)
  have hd : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
  have key : (f x).im / (2 * Real.pi) = (f y).im / (2 * Real.pi) := by
    refine hS.constant_of_mapsTo (f := fun x => (f x).im / (2 * Real.pi)) hd ?_ ?_ hx hy
    · exact (continuous_im.comp_continuousOn hf).div_const _
    · intro z hz
      obtain ⟨n, hn⟩ := hn z hz
      refine ⟨n, ?_⟩
      simp only [hn]
      have : ((n : ℂ) * (2 * Real.pi * I)).im = n * (2 * Real.pi) := by simp
      rw [this, mul_div_assoc, div_self (by positivity), mul_one]
  obtain ⟨m, hm⟩ := hn x hx
  obtain ⟨n, hn⟩ := hn y hy
  have h2 : ∀ k : ℤ, ((k : ℂ) * (2 * Real.pi * I)).im = k * (2 * Real.pi) := by intro k; simp
  rw [hm, hn, h2, h2] at key
  have h3 : (m : ℝ) = n := by
    have hp := Real.pi_pos
    field_simp at key
    exact key
  have h4 : m = n := by exact_mod_cast h3
  rw [hm, hn, h4]

/-- Two continuous logarithms of the same function differ by a constant on a connected set. -/
theorem sub_const_of_exp_eq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f g : X → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (h1 : ∀ x ∈ S, exp (f x) = exp (g x)) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    f x - g x = f y - g y :=
  const_of_exp_eq_one hS (f := fun x => f x - g x) (hf.sub hg)
    (fun x hx => by rw [exp_sub, h1 x hx, div_self (exp_ne_zero _)]) hx hy

/-- A nonvanishing continuous function on a convex open set has a continuous logarithm. -/
theorem exists_log {U : Set (ℝ × ℝ)} (hU : Convex ℝ U) (hU' : IsOpen U) (hne : U.Nonempty)
    {F : ℝ × ℝ → ℂ} (hF : ContinuousOn F U) (h0 : ∀ x ∈ U, F x ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, ContinuousOn L U ∧ ∀ x ∈ U, exp (L x) = F x := by
  have := hU.contractibleSpace hne
  have hsc : IsSimplyConnected U := by
    rw [IsSimplyConnected]
    infer_instance
  obtain ⟨f, hf, hf'⟩ := exists_continuousOn_eqOn_exp_comp hsc hU' hF (by
    rintro ⟨x, hx, h⟩
    exact h0 x hx h)
  exact ⟨f, hf, fun x hx => hf' hx⟩

/-- A nonvanishing continuous function on the plane has a continuous logarithm. -/
theorem exists_log_univ {F : ℝ × ℝ → ℂ} (hF : Continuous F) (h0 : ∀ x, F x ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ x, exp (L x) = F x := by
  obtain ⟨L, hL, hL'⟩ := exists_log convex_univ isOpen_univ univ_nonempty hF.continuousOn
    fun x _ => h0 x
  exact ⟨L, continuousOn_univ.1 hL, fun x => hL' x (mem_univ x)⟩

/-- A continuous complex function on the torus, nonzero except possibly at one point, has a
continuous logarithm on a punctured neighbourhood of that point. -/
theorem exists_log_punctured {F : ℝ × ℝ → ℂ} (hF : Continuous F) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (pa : ∀ s t, F (s + a, t) = F (s, t)) (pb : ∀ s t, F (s, t + b) = F (s, t))
    (h0 : ∀ s t, F (s, t) = 0 → (∃ m : ℤ, s = m * a) ∧ ∃ k : ℤ, t = k * b) :
    ∃ g : ℝ × ℝ → ℂ, ∀ s t, |s| < a → |t| < b → (s, t) ≠ 0 →
      ContinuousAt g (s, t) ∧ exp (g (s, t)) = F (s, t) := by
  have nz : ∀ {c x : ℝ}, 0 < c → 0 < x → x < c → ¬ ∃ m : ℤ, x = m * c := by
    rintro c x hc hx hxc ⟨m, rfl⟩
    have h1 : (0 : ℝ) < m := (mul_pos_iff_of_pos_right hc).1 hx
    have h2 : (m : ℝ) < 1 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_right h hc.le
      linarith
    have h3 : (0 : ℤ) < m := by exact_mod_cast h1
    have h4 : m < 1 := by exact_mod_cast h2
    omega
  obtain ⟨L, hL, hL'⟩ := exists_log (U := univ ×ˢ Ioo 0 b) (convex_univ.prod (convex_Ioo 0 b))
    (isOpen_univ.prod isOpen_Ioo) ⟨(0, b / 2), mem_univ _,
      by simp only; linarith, by simp only; linarith⟩
    hF.continuousOn (fun x hx h => nz hb hx.2.1 hx.2.2 (h0 x.1 x.2 h).2)
  obtain ⟨M₀, hM₀, hM₀'⟩ := exists_log (U := Ioo 0 a ×ˢ univ) ((convex_Ioo 0 a).prod convex_univ)
    (isOpen_Ioo.prod isOpen_univ) ⟨(a / 2, 0),
      ⟨by simp only; linarith, by simp only; linarith⟩, mem_univ _⟩
    hF.continuousOn (fun x hx h => nz ha hx.1.1 hx.1.2 (h0 x.1 x.2 h).1)
  -- normalise the second logarithm
  have hQ : IsPreconnected (Ioo 0 a ×ˢ Ioo 0 b) := isPreconnected_Ioo.prod isPreconnected_Ioo
  have hq0 : (a / 2, b / 2) ∈ Ioo 0 a ×ˢ Ioo 0 b :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set κ := L (a / 2, b / 2) - M₀ (a / 2, b / 2) with hκ
  have hκ1 : exp κ = 1 := by
    rw [hκ, exp_sub, hL' _ ⟨mem_univ _, hq0.2⟩, hM₀' _ ⟨hq0.1, mem_univ _⟩, div_self]
    intro h
    exact nz ha hq0.1.1 hq0.1.2 (h0 _ _ h).1
  set M : ℝ × ℝ → ℂ := fun x => M₀ x + κ with hMdef
  have hM : ContinuousOn M (Ioo 0 a ×ˢ univ) := hM₀.add continuousOn_const
  have hM' : ∀ x ∈ Ioo 0 a ×ˢ (univ : Set ℝ), exp (M x) = F x := by
    intro x hx
    rw [hMdef]
    simp only
    rw [exp_add, hκ1, mul_one, hM₀' x hx]
  have hLM : ∀ s t, 0 < s → s < a → 0 < t → t < b → L (s, t) = M (s, t) := by
    intro s t h1 h2 h3 h4
    have := sub_const_of_exp_eq hQ (hL.mono (prod_mono (subset_univ _) subset_rfl))
      (hM₀.mono (prod_mono subset_rfl (subset_univ _)))
      (fun x hx => (hL' x ⟨mem_univ _, hx.2⟩).trans (hM₀' x ⟨hx.1, mem_univ _⟩).symm)
      (show (s, t) ∈ Ioo 0 a ×ˢ Ioo 0 b from ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩) hq0
    rw [← hκ] at this
    simp only [hMdef]
    linear_combination this
  -- the two periods
  obtain ⟨κ₁, hκ₁, hL1⟩ : ∃ κ₁, exp κ₁ = 1 ∧
      ∀ s t, 0 < t → t < b → L (s + a, t) = L (s, t) + κ₁ := by
    have hc : ContinuousOn (fun x : ℝ × ℝ => L (x.1 + a, x.2)) (univ ×ˢ Ioo 0 b) :=
      hL.comp (by fun_prop) (fun x hx => ⟨mem_univ _, hx.2⟩)
    have he : ∀ x ∈ (univ : Set ℝ) ×ˢ Ioo 0 b, exp (L (x.1 + a, x.2)) = exp (L x) := by
      intro x hx
      rw [hL' (x.1 + a, x.2) ⟨mem_univ _, hx.2⟩, hL' x hx, pa]
    refine ⟨L (0 + a, b / 2) - L (0, b / 2), ?_, fun s t h1 h2 => ?_⟩
    · have := he (0, b / 2) ⟨mem_univ _, hq0.2⟩
      simp only at this
      rw [exp_sub, this, div_self (exp_ne_zero _)]
    · have := sub_const_of_exp_eq (isPreconnected_univ.prod isPreconnected_Ioo) hc hL he
        (show (s, t) ∈ (univ : Set ℝ) ×ˢ Ioo 0 b from ⟨mem_univ _, h1, h2⟩)
        (show ((0 : ℝ), b / 2) ∈ (univ : Set ℝ) ×ˢ Ioo 0 b from ⟨mem_univ _, hq0.2⟩)
      simp only at this
      linear_combination this
  obtain ⟨κ₂, hκ₂, hM1⟩ : ∃ κ₂, exp κ₂ = 1 ∧
      ∀ s t, 0 < s → s < a → M (s, t + b) = M (s, t) + κ₂ := by
    have hc : ContinuousOn (fun x : ℝ × ℝ => M (x.1, x.2 + b)) (Ioo 0 a ×ˢ univ) :=
      hM.comp (by fun_prop) (fun x hx => ⟨hx.1, mem_univ _⟩)
    have he : ∀ x ∈ Ioo 0 a ×ˢ (univ : Set ℝ), exp (M (x.1, x.2 + b)) = exp (M x) := by
      intro x hx
      rw [hM' (x.1, x.2 + b) ⟨hx.1, mem_univ _⟩, hM' x hx, pb]
    refine ⟨M (a / 2, 0 + b) - M (a / 2, 0), ?_, fun s t h1 h2 => ?_⟩
    · have := he (a / 2, 0) ⟨hq0.1, mem_univ _⟩
      simp only at this
      rw [exp_sub, this, div_self (exp_ne_zero _)]
    · have := sub_const_of_exp_eq (isPreconnected_Ioo.prod isPreconnected_univ) hc hM he
        (show (s, t) ∈ Ioo 0 a ×ˢ (univ : Set ℝ) from ⟨⟨h1, h2⟩, mem_univ _⟩)
        (show (a / 2, (0 : ℝ)) ∈ Ioo 0 a ×ˢ (univ : Set ℝ) from ⟨hq0.1, mem_univ _⟩)
      simp only at this
      linear_combination this
  classical
  let g : ℝ × ℝ → ℂ := fun x =>
    if 0 < x.2 then L x else if 0 < x.1 then M x else
      if x.1 < 0 then M (x.1 + a, x.2) - κ₁ else L (x.1, x.2 + b) - κ₂
  -- `g` agrees with each of the four branches where that branch is defined
  have g1 : ∀ x : ℝ × ℝ, 0 < x.2 → g x = L x := fun x hx => by simp only [g, ite_eq_left hx]
  have g2 : ∀ x : ℝ × ℝ, 0 < x.1 → x.1 < a → x.2 < b → g x = M x := by
    intro x h1 h2 h3
    by_cases hx : 0 < x.2
    · rw [g1 x hx]
      exact hLM x.1 x.2 h1 h2 hx h3
    · simp only [g, ite_eq_right hx, ite_eq_left h1]
  have g3 : ∀ x : ℝ × ℝ, x.1 < 0 → -a < x.1 → x.2 < b → g x = M (x.1 + a, x.2) - κ₁ := by
    intro x h1 h2 h3
    by_cases hx : 0 < x.2
    · rw [g1 x hx, ← hLM _ _ (by linarith) (by linarith) hx h3, hL1 _ _ hx h3]
      ring
    · simp only [g, ite_eq_right hx, ite_eq_right h1.not_gt, ite_eq_left h1]
  have g4 : ∀ x : ℝ × ℝ, x.2 < 0 → -b < x.2 → -a < x.1 → x.1 < a →
      g x = L (x.1, x.2 + b) - κ₂ := by
    intro x h1 h2 h3 h4
    rcases lt_trichotomy x.1 0 with hx | hx | hx
    · rw [g3 x hx h3 (by linarith)]
      have e1 := hL1 x.1 (x.2 + b) (by linarith) (by linarith)
      have e2 := hLM (x.1 + a) (x.2 + b) (by linarith) (by linarith) (by linarith) (by linarith)
      have e3 := hM1 (x.1 + a) x.2 (by linarith) (by linarith)
      linear_combination e1 - e2 - e3
    · simp only [g, ite_eq_right h1.not_gt, hx, lt_irrefl, ite_false]
    · rw [g2 x hx h4 (by linarith), ← sub_eq_zero]
      have e2 := hLM x.1 (x.2 + b) (by linarith) (by linarith) (by linarith) (by linarith)
      have e3 := hM1 x.1 x.2 (by linarith) (by linarith)
      linear_combination -e2 - e3
  refine ⟨g, fun s t hs ht hst => ?_⟩
  rw [abs_lt] at hs ht
  have c1 : Continuous (Prod.fst : ℝ × ℝ → ℝ) := continuous_fst
  have c2 : Continuous (Prod.snd : ℝ × ℝ → ℝ) := continuous_snd
  rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
  · -- lower half
    have hev : g =ᶠ[𝓝 (s, t)] fun x => L (x.1, x.2 + b) - κ₂ := by
      filter_upwards [(isOpen_lt c2 continuous_const).mem_nhds (show (s, t).2 < 0 from ht0),
        (isOpen_lt continuous_const c2).mem_nhds (show -b < (s, t).2 from ht.1),
        (isOpen_lt continuous_const c1).mem_nhds (show -a < (s, t).1 from hs.1),
        (isOpen_lt c1 continuous_const).mem_nhds (show (s, t).1 < a from hs.2)] with x h1 h2 h3 h4
      exact g4 x h1 h2 h3 h4
    have hmem : (s, t + b) ∈ (univ : Set ℝ) ×ˢ Ioo 0 b := ⟨mem_univ _, by linarith, by linarith⟩
    refine ⟨ContinuousAt.congr ?_ hev.symm, ?_⟩
    · have h1 := hL.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)
      have h2 : ContinuousAt (fun x : ℝ × ℝ => (x.1, x.2 + b)) (s, t) := by fun_prop
      exact (ContinuousAt.comp (f := fun x : ℝ × ℝ => (x.1, x.2 + b)) (x := (s, t)) h1 h2).sub
        continuousAt_const
    · rw [hev.self_of_nhds, exp_sub, hκ₂, div_one, hL' _ hmem, pb]
  · subst ht0
    have hs0 : s ≠ 0 := fun h => hst (by rw [h]; rfl)
    rcases lt_or_gt_of_ne hs0 with hs1 | hs1
    · have hev : g =ᶠ[𝓝 (s, 0)] fun x => M (x.1 + a, x.2) - κ₁ := by
        filter_upwards [(isOpen_lt c1 continuous_const).mem_nhds (show (s, (0 : ℝ)).1 < 0 from hs1),
          (isOpen_lt continuous_const c1).mem_nhds (show -a < (s, (0 : ℝ)).1 from hs.1),
          (isOpen_lt c2 continuous_const).mem_nhds
            (show (s, (0 : ℝ)).2 < b from hb)] with x h1 h2 h3
        exact g3 x h1 h2 h3
      have hmem : (s + a, (0 : ℝ)) ∈ Ioo 0 a ×ˢ (univ : Set ℝ) :=
        ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
      refine ⟨ContinuousAt.congr ?_ hev.symm, ?_⟩
      · have h1 := hM.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
        have h2 : ContinuousAt (fun x : ℝ × ℝ => (x.1 + a, x.2)) (s, 0) := by fun_prop
        exact (ContinuousAt.comp (f := fun x : ℝ × ℝ => (x.1 + a, x.2)) (x := (s, 0)) h1 h2).sub
          continuousAt_const
      · rw [hev.self_of_nhds, exp_sub, hκ₁, div_one, hM' _ hmem, pa]
    · have hev : g =ᶠ[𝓝 (s, 0)] M := by
        filter_upwards [(isOpen_lt continuous_const c1).mem_nhds (show 0 < (s, (0 : ℝ)).1 from hs1),
          (isOpen_lt c1 continuous_const).mem_nhds (show (s, (0 : ℝ)).1 < a from hs.2),
          (isOpen_lt c2 continuous_const).mem_nhds
            (show (s, (0 : ℝ)).2 < b from hb)] with x h1 h2 h3
        exact g2 x h1 h2 h3
      have hmem : (s, (0 : ℝ)) ∈ Ioo 0 a ×ˢ (univ : Set ℝ) := ⟨⟨hs1, hs.2⟩, mem_univ _⟩
      refine ⟨ContinuousAt.congr ?_ hev.symm, ?_⟩
      · exact hM.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
      · rw [hev.self_of_nhds, hM' _ hmem]
  · have hev : g =ᶠ[𝓝 (s, t)] L := by
      filter_upwards [(isOpen_lt continuous_const c2).mem_nhds (show 0 < (s, t).2 from ht0)]
        with x h1
      exact g1 x h1
    have hmem : (s, t) ∈ (univ : Set ℝ) ×ˢ Ioo 0 b := ⟨mem_univ _, ht0, ht.2⟩
    refine ⟨ContinuousAt.congr ?_ hev.symm, ?_⟩
    · exact hL.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)
    · rw [hev.self_of_nhds, hL' _ hmem]

/-- Two closed curves in the plane that meet at one point only, and pass through it once per period,
do not cross there. The chart `H` takes the first curve to the first axis and the second curve to
the second axis, and `τ`, `τ'` find the parameters of the points of the curves near the common
point `q`. -/
theorem no_single_crossing {G D : ℝ → ℂ} (hG : Continuous G) (hD : Continuous D) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (pG : ∀ s, G (s + a) = G s) (pD : ∀ t, D (t + b) = D t)
    (hcoin : ∀ s t, G s = D t → (∃ m : ℤ, s = m * a) ∧ ∃ k : ℤ, t = k * b)
    (H : OpenPartialHomeomorph ℂ (ℝ × ℝ)) {q : ℂ} (hq : q ∈ H.source) (hq0 : H q = 0)
    (hG0 : G 0 = q) (hD0 : D 0 = q) {U : Set ℂ} (hU : U ∈ 𝓝 q) {τ τ' : ℂ → ℝ}
    (hτc : ContinuousOn τ {z | z ∈ U ∧ (H z).2 = 0})
    (hτ : ∀ z ∈ U, (H z).2 = 0 → G (τ z) = z ∧ |τ z| < a)
    (hτc' : ContinuousOn τ' {z | z ∈ U ∧ (H z).1 = 0})
    (hτ' : ∀ z ∈ U, (H z).1 = 0 → D (τ' z) = z ∧ |τ' z| < b) : False := by
  obtain ⟨g, hg⟩ := exists_log_punctured (F := fun x => G x.1 - D x.2) (by fun_prop) ha hb
    (fun s t => by simp only [pG]) (fun s t => by simp only [pD])
    (fun s t h => hcoin s t (sub_eq_zero.1 h))
  simp only at hg
  have h0t : (0 : ℝ × ℝ) ∈ H.target := hq0 ▸ H.map_source hq
  have hs0 : H.symm 0 = q := by rw [← hq0, H.left_inv hq]
  -- a square on which everything is defined
  obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, Metric.ball (0 : ℝ × ℝ) ε ⊆ H.target ∩ H.symm ⁻¹' U := by
    refine Metric.mem_nhds_iff.1 (inter_mem (H.open_target.mem_nhds h0t) ?_)
    refine (H.continuousAt_symm h0t).preimage_mem_nhds ?_
    rwa [hs0]
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ > 0, Metric.closedBall q ρ ⊆ H.source ∩ H ⁻¹' Metric.ball 0 ε := by
    refine Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (H.open_source.mem_nhds hq) ?_)
    refine (H.continuousAt hq).preimage_mem_nhds ?_
    rw [hq0]
    exact Metric.ball_mem_nhds _ hε
  let c : ℝ → ℂ := fun θ => q + ρ * exp (θ * I)
  have hc : Continuous c := by fun_prop
  have hcm : ∀ θ, c θ ∈ Metric.closedBall q ρ := by
    intro θ
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [c, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos hρ, le_refl]
  let P : ℝ → ℝ × ℝ := fun θ => H (c θ)
  have hP : Continuous P :=
    H.continuousOn.comp_continuous hc fun θ => (hρs (hcm θ)).1
  have hPb : ∀ θ, |(P θ).1| < ε ∧ |(P θ).2| < ε := by
    intro θ
    have := (hρs (hcm θ)).2
    rw [mem_preimage, Metric.mem_ball, dist_zero_right, Prod.norm_def, sup_lt_iff] at this
    exact this
  have hball : ∀ {x y : ℝ}, |x| < ε → |y| < ε → (x, y) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
    intro x y hx hy
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, sup_lt_iff]
    exact ⟨hx, hy⟩
  have hPinv : ∀ θ, H.symm (P θ) = c θ := fun θ => H.left_inv (hρs (hcm θ)).1
  have hP0 : ∀ θ, P θ ≠ 0 := by
    intro θ h
    have h1 := hPinv θ
    rw [h, hs0] at h1
    simp only [c] at h1
    have h2 : (ρ : ℂ) * exp (θ * I) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hρ.ne' (by exact_mod_cast h3)
    · exact exp_ne_zero _ h3
  have hper : ∀ θ, c (θ + 2 * Real.pi) = c θ := by
    intro θ
    simp only [c]
    push_cast
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
  have hPper : ∀ θ, P (θ + 2 * Real.pi) = P θ := fun θ => by simp only [P, hper]
  -- clamp to the unit interval
  let k : ℝ → ℝ := fun l => max 0 (min 1 l)
  have hk : Continuous k := by fun_prop
  have hk0 : ∀ l, 0 ≤ k l := fun l => le_max_left _ _
  have hk1 : ∀ l, k l ≤ 1 := fun l => max_le zero_le_one (min_le_left _ _)
  have hsc : ∀ {l y : ℝ}, 0 ≤ l → l ≤ 1 → |y| < ε → |l * y| < ε := by
    intro l y h1 h2 h3
    rw [abs_mul, abs_of_nonneg h1]
    calc l * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ < ε := by rwa [one_mul]
  have m1 : ∀ x : ℝ × ℝ, ((P x.2).1, k x.1 * (P x.2).2) ∈ Metric.ball (0 : ℝ × ℝ) ε := fun x =>
    hball (hPb _).1 (hsc (hk0 _) (hk1 _) (hPb _).2)
  have m2 : ∀ x : ℝ × ℝ, ((0 : ℝ), (1 - k x.1) * -(P x.2).2) ∈ Metric.ball (0 : ℝ × ℝ) ε :=
    fun x => hball (by simpa using hε) (hsc (by linarith [hk1 x.1]) (by linarith [hk0 x.1])
      (by rw [abs_neg]; exact (hPb _).2))
  let Φ : ℝ × ℝ → ℂ := fun x => H.symm ((P x.2).1, k x.1 * (P x.2).2) -
    H.symm (0, (1 - k x.1) * -(P x.2).2)
  have hΦ : Continuous Φ := by
    refine Continuous.sub ?_ ?_
    · exact H.continuousOn_symm.comp_continuous (by fun_prop) fun x => (hεs (m1 x)).1
    · exact H.continuousOn_symm.comp_continuous (by fun_prop) fun x => (hεs (m2 x)).1
  have hΦ0 : ∀ x, Φ x ≠ 0 := by
    intro x hx
    have h1 := H.symm.injOn (hεs (m1 x)).1 (hεs (m2 x)).1 (sub_eq_zero.1 hx)
    rw [Prod.mk.injEq] at h1
    refine hP0 x.2 (Prod.ext h1.1 ?_)
    have h2 := h1.2
    simp only [Prod.snd_zero]
    linarith
  obtain ⟨M, hM, hM'⟩ := exists_log_univ hΦ hΦ0
  -- the parameters of the two curves
  let s : ℝ → ℝ := fun θ => τ (H.symm ((P θ).1, 0))
  let t : ℝ → ℝ := fun θ => τ' (H.symm (0, -(P θ).2))
  have n1 : ∀ θ, ((P θ).1, (0 : ℝ)) ∈ Metric.ball (0 : ℝ × ℝ) ε := fun θ =>
    hball (hPb _).1 (by simpa using hε)
  have n2 : ∀ θ, ((0 : ℝ), -(P θ).2) ∈ Metric.ball (0 : ℝ × ℝ) ε := fun θ =>
    hball (by simpa using hε) (by rw [abs_neg]; exact (hPb _).2)
  have r1 : ∀ θ, H (H.symm ((P θ).1, 0)) = ((P θ).1, 0) := fun θ => H.right_inv (hεs (n1 θ)).1
  have r2 : ∀ θ, H (H.symm (0, -(P θ).2)) = (0, -(P θ).2) := fun θ => H.right_inv (hεs (n2 θ)).1
  have hs : Continuous s := by
    refine hτc.comp_continuous ?_ fun θ => ⟨(hεs (n1 θ)).2, by rw [r1]⟩
    exact H.continuousOn_symm.comp_continuous (by fun_prop) fun θ => (hεs (n1 θ)).1
  have ht : Continuous t := by
    refine hτc'.comp_continuous ?_ fun θ => ⟨(hεs (n2 θ)).2, by rw [r2]⟩
    exact H.continuousOn_symm.comp_continuous (by fun_prop) fun θ => (hεs (n2 θ)).1
  have hs' : ∀ θ, G (s θ) = H.symm ((P θ).1, 0) ∧ |s θ| < a := fun θ =>
    hτ _ (hεs (n1 θ)).2 (by rw [r1])
  have ht' : ∀ θ, D (t θ) = H.symm (0, -(P θ).2) ∧ |t θ| < b := fun θ =>
    hτ' _ (hεs (n2 θ)).2 (by rw [r2])
  have hst : ∀ θ, (s θ, t θ) ≠ 0 := by
    intro θ h
    rw [Prod.mk_eq_zero] at h
    have e1 := (hs' θ).1
    have e2 := (ht' θ).1
    rw [h.1, hG0] at e1
    rw [h.2, hD0] at e2
    have e3 := r1 θ
    have e4 := r2 θ
    rw [← e1, hq0] at e3
    rw [← e2, hq0] at e4
    refine hP0 θ (Prod.ext (congrArg Prod.fst e3).symm ?_)
    have := congrArg Prod.snd e4
    simp only [Prod.snd_zero] at this ⊢
    linarith
  have hgc : Continuous fun θ => g (s θ, t θ) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have h1 := (hg _ _ (hs' θ).2 (ht' θ).2 (hst θ)).1
    exact ContinuousAt.comp (f := fun θ => (s θ, t θ)) (x := θ) h1
      (hs.prodMk ht).continuousAt
  have hge : ∀ θ, exp (g (s θ, t θ)) = Φ (0, θ) := by
    intro θ
    rw [(hg _ _ (hs' θ).2 (ht' θ).2 (hst θ)).2, (hs' θ).1, (ht' θ).1]
    simp [Φ, k]
  have hsper : s (0 + 2 * Real.pi) = s 0 := by simp only [s, hPper]
  have htper : t (0 + 2 * Real.pi) = t 0 := by simp only [t, hPper]
  -- winding number of `Φ (0, ·)`
  have w0 : M (0, 0 + 2 * Real.pi) - M (0, 0) = 0 := by
    have := sub_const_of_exp_eq (S := (univ : Set ℝ)) isPreconnected_univ
      (f := fun θ => M (0, θ)) (g := fun θ => g (s θ, t θ)) (by fun_prop) hgc.continuousOn
      (fun θ _ => by rw [hM', hge]) (mem_univ (0 + 2 * Real.pi)) (mem_univ 0)
    simp only [hsper, htper] at this
    linear_combination this
  -- it does not depend on the first variable
  have w1 : M (1, 0 + 2 * Real.pi) - M (1, 0) = M (0, 0 + 2 * Real.pi) - M (0, 0) := by
    refine sub_const_of_exp_eq (S := (univ : Set ℝ)) isPreconnected_univ
      (f := fun l => M (l, 0 + 2 * Real.pi)) (g := fun l => M (l, 0)) (by fun_prop) (by fun_prop)
      (fun l _ => ?_) (mem_univ 1) (mem_univ 0)
    rw [hM', hM']
    simp only [Φ, hPper]
  -- winding number of a circle
  have w2 : M (1, 0 + 2 * Real.pi) - M (1, 0) = 2 * Real.pi * I := by
    have := sub_const_of_exp_eq (S := (univ : Set ℝ)) isPreconnected_univ
      (f := fun θ => M (1, θ)) (g := fun θ : ℝ => ((Real.log ρ : ℝ) : ℂ) + θ * I) (by fun_prop)
      (by fun_prop) (fun θ _ => ?_) (mem_univ (0 + 2 * Real.pi)) (mem_univ 0)
    · push_cast at this
      linear_combination this
    · rw [hM', exp_add, ← ofReal_exp, Real.exp_log hρ]
      simp only [Φ, k, min_self, max_eq_right zero_le_one, one_mul, sub_self, zero_mul]
      have := hPinv θ
      rw [show ((P θ).1, (P θ).2) = P θ from rfl, this, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hs0]
      simp only [c]
      ring
  rw [w1, w0] at w2
  exact two_pi_I_ne_zero w2.symm

end ThreeVertexLineCoverPseudolineArrangements
