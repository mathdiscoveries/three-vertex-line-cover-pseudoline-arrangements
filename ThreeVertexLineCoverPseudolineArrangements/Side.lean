/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVertexLineCoverPseudolineArrangements.Separate
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# The two sides of a pseudoline on the sphere

Let `L` be a pseudoline whose full inverse image on the sphere is the range of a continuous path `Γ`
with `Γ (t + 1) = -Γ t`. This inverse image divides the sphere into two sides that the antipodal map
exchanges, and `exists_side` gives a function that is `1` on one side and `-1` on the other. In an
arrangement of at least two members every member has such a path, and `exists_sides` gives such
functions for all members, collected in `Sides`.
-/

public section

open Set Topology

namespace ThreeVertexLineCoverPseudolineArrangements

theorem joinedIn_segment {U : Set S2} {Γ : ℝ → S2} (hc : Continuous Γ) {u v : ℝ} (huv : u ≤ v)
    (h : ∀ t ∈ Icc u v, Γ t ∈ U) : JoinedIn U (Γ u) (Γ v) := by
  have h1 := ((convex_Icc u v).isPathConnected ⟨u, left_mem_Icc.2 huv⟩).image hc
  refine (h1.joinedIn _ ⟨u, left_mem_Icc.2 huv, rfl⟩ _ ⟨v, right_mem_Icc.2 huv, rfl⟩).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

theorem joinedIn_neg_S2 {L : Set RP2} {x y : S2} (h : JoinedIn {z | toRP2 z ∉ L} x y) :
    JoinedIn {z | toRP2 z ∉ L} (-x) (-y) := by
  refine (h.map (f := fun z : S2 => -z) continuous_neg.continuousOn).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  change toRP2 (-z) ∉ L
  rw [toRP2_neg]
  exact hz

/-- A point off a pseudoline is joined, off the pseudoline, to any chosen point off the pseudoline
or to its opposite. -/
theorem joined_or {L : Set RP2} (hL : IsConnected Lᶜ) {Γ : ℝ → S2} (hc : Continuous Γ)
    (ho : ∀ t, Γ (t + 1) = -Γ t) (hr : ∀ x : S2, toRP2 x ∈ L ↔ x ∈ range Γ) {x₀ x : S2}
    (h₀ : toRP2 x₀ ∉ L) (hx : toRP2 x ∉ L) :
    JoinedIn {z | toRP2 z ∉ L} x₀ x ∨ JoinedIn {z | toRP2 z ∉ L} (-x₀) x := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace S2 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S2
  set U : Set S2 := {z | toRP2 z ∉ L} with hU
  have hp : Function.Periodic Γ 2 := fun t => by
    rw [← one_add_one_eq_two, ← add_assoc, ho, ho, neg_neg]
  have hUo : IsOpen U := by
    have h1 : U = (range Γ)ᶜ := by
      ext z
      exact not_congr (hr z)
    rw [h1, ← hp.image_Icc two_pos 0, isOpen_compl_iff]
    exact (isCompact_Icc.image hc).isClosed
  let V : Set S2 := {z | JoinedIn U x₀ z ∨ JoinedIn U (-x₀) z}
  let W : Set S2 := {z | z ∈ U ∧ z ∉ V}
  have hVo : IsOpen V := (hUo.pathComponentIn x₀).union (hUo.pathComponentIn (-x₀))
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    refine Filter.mem_of_superset ((hUo.pathComponentIn z).mem_nhds
      (mem_pathComponentIn_self hz.1)) fun y (hy : JoinedIn U z y) => ⟨hy.target_mem, ?_⟩
    rintro (h | h)
    · exact hz.2 (Or.inl (h.trans hy.symm))
    · exact hz.2 (Or.inr (h.trans hy.symm))
  have hVn : ∀ z, z ∈ V → -z ∈ V := by
    rintro z (h | h)
    · exact Or.inr (joinedIn_neg_S2 h)
    · refine Or.inl ?_
      have := (joinedIn_neg_S2 h)
      rwa [neg_neg] at this
  have hUn : ∀ z, z ∈ U → -z ∈ U := fun z hz => by
    change toRP2 (-z) ∉ L
    rw [toRP2_neg]
    exact hz
  have hWn : ∀ z, z ∈ W → -z ∈ W := fun z hz => ⟨hUn z hz.1, fun h => hz.2 (by
    have := hVn _ h
    rwa [neg_neg] at this)⟩
  have sat : ∀ T : Set S2, (∀ z, z ∈ T → -z ∈ T) → IsOpen T →
      IsOpen {q | ∃ z ∈ T, toRP2 z = q} ∧ ∀ z, toRP2 z ∈ {q | ∃ z ∈ T, toRP2 z = q} → z ∈ T := by
    intro T hT hTo
    have key : ∀ z, toRP2 z ∈ {q | ∃ z ∈ T, toRP2 z = q} → z ∈ T := by
      rintro z ⟨y, hy, hyz⟩
      rcases toRP2_eq_iff.1 hyz with h | h
      · exact h ▸ hy
      · have := hT y hy
        rwa [h, neg_neg] at this
    refine ⟨?_, key⟩
    rw [← isQuotientMap_toRP2.isOpen_preimage]
    convert hTo using 1
    ext z
    exact ⟨key z, fun hz => ⟨z, hz, rfl⟩⟩
  obtain ⟨oV, mV⟩ := sat V hVn hVo
  obtain ⟨oW, mW⟩ := sat W hWn hWo
  by_contra hcon
  obtain ⟨q, -, hq1, hq2⟩ := hL.2 _ _ oV oW (fun q hq => by
      obtain ⟨z, rfl⟩ := toRP2_surjective q
      by_cases hz : z ∈ V
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr ⟨z, ⟨hq, hz⟩, rfl⟩)
    ⟨toRP2 x₀, h₀, x₀, Or.inl (JoinedIn.refl h₀), rfl⟩ ⟨toRP2 x, hx, x, ⟨hx, hcon⟩, rfl⟩
  obtain ⟨z, rfl⟩ := toRP2_surjective q
  exact (mW z hq2).2 (mV z hq1)

/-- The side function of a pseudoline: it is `1` or `-1` off the pseudoline, it is constant along
paths that avoid the pseudoline, and it changes sign under the antipodal map. -/
theorem exists_side {L : Set RP2} (hL : IsConnected Lᶜ) {Γ : ℝ → S2} (hc : Continuous Γ)
    (ho : ∀ t, Γ (t + 1) = -Γ t) (hr : ∀ x : S2, toRP2 x ∈ L ↔ x ∈ range Γ) :
    ∃ s : S2 → ℝ, (∀ x, s (-x) = -s x) ∧ (∀ x, toRP2 x ∉ L → s x * s x = 1) ∧
      ∀ x y, JoinedIn {z | toRP2 z ∉ L} x y → s x = s y := by
  classical
  obtain ⟨q, hq⟩ := hL.1
  obtain ⟨x₀, rfl⟩ := toRP2_surjective q
  have hU : {z : S2 | toRP2 z ∉ L} = (range Γ)ᶜ := by
    ext z
    exact not_congr (hr z)
  have hno : ∀ z, JoinedIn {z | toRP2 z ∉ L} x₀ z → ¬ JoinedIn {z | toRP2 z ∉ L} (-x₀) z := by
    intro z h1 h2
    have := h1.trans h2.symm
    rw [hU] at this
    exact not_joinedIn_neg hc ho x₀ this
  have hneg : ∀ z, JoinedIn {z | toRP2 z ∉ L} x₀ (-z) ↔ JoinedIn {z | toRP2 z ∉ L} (-x₀) z :=
    fun z => ⟨fun h => by simpa using (joinedIn_neg_S2 h), fun h => by simpa using (joinedIn_neg_S2 h)⟩
  have hneg' : ∀ z, JoinedIn {z | toRP2 z ∉ L} (-x₀) (-z) ↔ JoinedIn {z | toRP2 z ∉ L} x₀ z :=
    fun z => ⟨fun h => by simpa using (joinedIn_neg_S2 h), fun h => by simpa using (joinedIn_neg_S2 h)⟩
  refine ⟨fun z => if JoinedIn {z | toRP2 z ∉ L} x₀ z then 1 else
    if JoinedIn {z | toRP2 z ∉ L} (-x₀) z then -1 else 0, fun x => ?_, fun x hx => ?_,
    fun x y hxy => ?_⟩
  · simp only [hneg, hneg']
    by_cases h1 : JoinedIn {z | toRP2 z ∉ L} x₀ x
    · simp [h1, hno x h1]
    · by_cases h2 : JoinedIn {z | toRP2 z ∉ L} (-x₀) x <;> simp [h1, h2]
  · rcases joined_or hL hc ho hr hq hx with h | h
    · simp [h]
    · have h1 : ¬ JoinedIn {z | toRP2 z ∉ L} x₀ x := fun h1 => hno x h1 h
      simp [h, h1]
  · have e : ∀ w, JoinedIn {z | toRP2 z ∉ L} w x ↔ JoinedIn {z | toRP2 z ∉ L} w y :=
      fun w => ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
    simp only [e]

/-- Side functions for all members of an arrangement. -/
structure Sides {n : ℕ} (A : PseudolineArrangement n) where
  /-- The side function of a member. -/
  s : Fin n → S2 → ℝ
  neg : ∀ m x, s m (-x) = -s m x
  sq : ∀ m x, toRP2 x ∉ A.curve m → s m x * s m x = 1
  joined : ∀ m x y, JoinedIn {z | toRP2 z ∉ A.curve m} x y → s m x = s m y

namespace PseudolineArrangement

variable {n : ℕ} (A : PseudolineArrangement n)

theorem exists_sides (hn : 2 ≤ n) : Nonempty (Sides A) := by
  have h : ∀ m, ∃ s : S2 → ℝ, (∀ x, s (-x) = -s x) ∧
      (∀ x, toRP2 x ∉ A.curve m → s x * s x = 1) ∧
      ∀ x y, JoinedIn {z | toRP2 z ∉ A.curve m} x y → s x = s y := fun m => by
    obtain ⟨Γ, hc, ho, -, hr⟩ := A.exists_lift hn m
    exact exists_side (A.isPseudoline m).2 hc ho hr
  choose s h1 h2 h3 using h
  exact ⟨⟨s, h1, h2, h3⟩⟩

/-- The lift of a member, started at a given point of the member. -/
theorem exists_lift_at (hn : 2 ≤ n) (i : Fin n) {x : S2} (hx : toRP2 x ∈ A.curve i) :
    ∃ Γ : ℝ → S2, Continuous Γ ∧ (∀ t, Γ (t + 1) = -Γ t) ∧
      (∀ s t, toRP2 (Γ s) = toRP2 (Γ t) → ∃ m : ℤ, s = t + m) ∧
      (∀ x : S2, toRP2 x ∈ A.curve i ↔ x ∈ range Γ) ∧ Γ 0 = x := by
  obtain ⟨Γ, hc, ho, hi, hr⟩ := A.exists_lift hn i
  obtain ⟨t₀, rfl⟩ := (hr x).1 hx
  refine ⟨fun t => Γ (t₀ + t), hc.comp (by fun_prop), fun t => ?_, fun s t h => ?_, fun y => ?_,
    by simp⟩
  · change Γ (t₀ + (t + 1)) = -Γ (t₀ + t)
    rw [← add_assoc, ho]
  · obtain ⟨m, hm⟩ := hi _ _ h
    exact ⟨m, by linarith⟩
  · rw [hr]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t - t₀, by simp⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl⟩

variable {A}

theorem eq_of_mem {i j : Fin n} (hij : i ≠ j) {p q : RP2} (hp : p ∈ A.curve i)
    (hp' : p ∈ A.curve j) (hq : q ∈ A.curve i) (hq' : q ∈ A.curve j) : p = q := by
  obtain ⟨r, hr, -⟩ := A.cross i j hij
  have h1 : p ∈ A.curve i ∩ A.curve j := ⟨hp, hp'⟩
  have h2 : q ∈ A.curve i ∩ A.curve j := ⟨hq, hq'⟩
  rw [hr] at h1 h2
  exact h1.trans h2.symm

theorem exists_common {i j : Fin n} (hij : i ≠ j) : ∃ p, p ∈ A.curve i ∧ p ∈ A.curve j := by
  obtain ⟨r, hr, -⟩ := A.cross i j hij
  have h1 : r ∈ A.curve i ∩ A.curve j := by rw [hr]; exact mem_singleton r
  exact ⟨r, h1⟩

end PseudolineArrangement

theorem PseudolineArrangement.infinite_curve {n : ℕ} (A : PseudolineArrangement n) (hn : 2 ≤ n)
    (i : Fin n) : (A.curve i).Infinite := by
  obtain ⟨Γ, -, -, hi, hr⟩ := A.exists_lift hn i
  have h1 : (Ioo (0 : ℝ) 1).Infinite := Ioo_infinite one_pos
  have h2 : InjOn (fun t => toRP2 (Γ t)) (Ioo (0 : ℝ) 1) := by
    intro s hs t ht h
    obtain ⟨m, hm⟩ := hi _ _ h
    have h3 : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
    have h4 : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h5 : -1 < m := by exact_mod_cast h3
    have h6 : m < 1 := by exact_mod_cast h4
    have h7 : m = 0 := by omega
    rw [hm, h7, Int.cast_zero, add_zero]
  refine (h1.image h2).mono ?_
  rintro _ ⟨t, -, rfl⟩
  exact (hr _).2 ⟨t, rfl⟩

/-- Up to sign, every point of an odd path has a parameter in the unit interval. -/
theorem exists_param {Γ : ℝ → S2} (ho : ∀ t, Γ (t + 1) = -Γ t) (t : ℝ) :
    ∃ u ∈ Ico (0 : ℝ) 1, toRP2 (Γ u) = toRP2 (Γ t) := by
  have hp : Function.Periodic (fun t => toRP2 (Γ t)) 1 := fun t => by
    change toRP2 (Γ (t + 1)) = _
    rw [ho, toRP2_neg]
  obtain ⟨u, hu, h⟩ := hp.exists_mem_Ico₀ one_pos t
  exact ⟨u, hu, h.symm⟩

namespace Sides

variable {n : ℕ} {A : PseudolineArrangement n} (S : Sides A)

theorem eq_or_neg {x y : S2} (h : toRP2 x = toRP2 y) :
    ∃ e : ℝ, e * e = 1 ∧ ∀ m, S.s m x = e * S.s m y := by
  rcases toRP2_eq_iff.1 h with rfl | rfl
  · exact ⟨1, by norm_num, fun m => by ring⟩
  · exact ⟨-1, by norm_num, fun m => by rw [S.neg]; ring⟩

/-- Along a member `ℓ`, the product of the side functions of two other members through the same
point `z` of `ℓ` is constant away from `z`. -/
theorem pair_const (hn : 2 ≤ n) {l m m' : Fin n} (hm : l ≠ m) (hm' : l ≠ m') {z x y : S2}
    (hzl : toRP2 z ∈ A.curve l) (hzm : toRP2 z ∈ A.curve m) (hzm' : toRP2 z ∈ A.curve m')
    (hx : toRP2 x ∈ A.curve l) (hy : toRP2 y ∈ A.curve l) (hxz : toRP2 x ≠ toRP2 z)
    (hyz : toRP2 y ≠ toRP2 z) : S.s m x * S.s m' x = S.s m y * S.s m' y := by
  obtain ⟨Γ, hc, ho, hi, hr, rfl⟩ := A.exists_lift_at hn l hzl
  have off : ∀ k, l ≠ k → toRP2 (Γ 0) ∈ A.curve k → ∀ t ∈ Ioo (0 : ℝ) 1,
      toRP2 (Γ t) ∉ A.curve k := by
    intro k hk hk0 t ht h
    obtain ⟨j, hj⟩ := hi _ _ (PseudolineArrangement.eq_of_mem hk ((hr _).2 ⟨t, rfl⟩) h hzl hk0)
    rw [zero_add] at hj
    rw [hj] at ht
    have h1 : 0 < j := by exact_mod_cast ht.1
    have h2 : j < 1 := by exact_mod_cast ht.2
    omega
  have con : ∀ k, l ≠ k → toRP2 (Γ 0) ∈ A.curve k → ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      u ≤ v → S.s k (Γ u) = S.s k (Γ v) := by
    intro k hk hk0 u hu v hv huv
    refine S.joined k _ _ (joinedIn_segment hc huv fun t ht => off k hk hk0 t ⟨?_, ?_⟩)
    · exact hu.1.trans_le ht.1
    · exact ht.2.trans_lt hv.2
  have par : ∀ w, toRP2 w ∈ A.curve l → toRP2 w ≠ toRP2 (Γ 0) →
      ∃ t ∈ Ioo (0 : ℝ) 1, toRP2 w = toRP2 (Γ t) := by
    intro w hw hw0
    obtain ⟨t, rfl⟩ := (hr w).1 hw
    obtain ⟨u, hu, h⟩ := exists_param ho t
    refine ⟨u, ⟨hu.1.lt_of_ne ?_, hu.2⟩, h.symm⟩
    rintro rfl
    exact hw0 h.symm
  obtain ⟨u, hu, hxu⟩ := par x hx hxz
  obtain ⟨v, hv, hyv⟩ := par y hy hyz
  obtain ⟨e, he, h1⟩ := S.eq_or_neg hxu
  obtain ⟨f, hf, h2⟩ := S.eq_or_neg hyv
  have c : ∀ k, l ≠ k → toRP2 (Γ 0) ∈ A.curve k → S.s k (Γ u) = S.s k (Γ v) := by
    intro k hk hk0
    rcases le_total u v with h | h
    · exact con k hk hk0 u hu v hv h
    · exact (con k hk hk0 v hv u hu h).symm
  rw [h1, h1, h2, h2, c m hm hzm, c m' hm' hzm']
  linear_combination (S.s m (Γ v) * S.s m' (Γ v)) * (he - hf)

end Sides

/-- Parameters and points of intersection along every member, started at chosen points `X`. -/
structure Frame {n : ℕ} {A : PseudolineArrangement n} (S : Sides A) (X : Fin n → S2) where
  /-- The parameter at which the member `l` meets the member `m`. -/
  h : Fin n → Fin n → ℝ
  /-- The point of the sphere at which the lift of `l` meets the lift of `m`. -/
  p : Fin n → Fin n → S2
  left : ∀ l m, toRP2 (X l) ∉ A.curve m → toRP2 (p l m) ∈ A.curve l
  right : ∀ l m, toRP2 (X l) ∉ A.curve m → toRP2 (p l m) ∈ A.curve m
  lt : ∀ l m m', toRP2 (X l) ∉ A.curve m → toRP2 (X l) ∉ A.curve m' → h l m < h l m' →
    S.s m (p l m') = -S.s m (X l) ∧ S.s m' (p l m) = S.s m' (X l)
  eq : ∀ l m m', h l m = h l m' → p l m = p l m'
  inj : ∀ l m m', toRP2 (X l) ∉ A.curve m → toRP2 (X l) ∉ A.curve m' →
    toRP2 (p l m) ∈ A.curve m' → h l m = h l m'
  const : ∀ l m m₁ m₂, l ≠ m → toRP2 (X l) ∈ A.curve m → toRP2 (X l) ∉ A.curve m₁ →
    toRP2 (X l) ∉ A.curve m₂ → S.s m (p l m₁) = S.s m (p l m₂)

theorem exists_frame {n : ℕ} {A : PseudolineArrangement n} (S : Sides A) (hn : 2 ≤ n)
    (X : Fin n → S2) (hX : ∀ l, toRP2 (X l) ∈ A.curve l) : Nonempty (Frame S X) := by
  choose Γ hc ho hi hr h0 using fun l => A.exists_lift_at hn l (hX l)
  have hit : ∀ l m, ∃ t : ℝ, toRP2 (X l) ∉ A.curve m → t ∈ Ioo (0 : ℝ) 1 ∧
      toRP2 (Γ l t) ∈ A.curve m := by
    intro l m
    by_cases h : toRP2 (X l) ∈ A.curve m
    · exact ⟨0, fun h' => absurd h h'⟩
    have hlm : l ≠ m := by
      rintro rfl
      exact h (hX l)
    obtain ⟨q, hq1, hq2⟩ := PseudolineArrangement.exists_common (A := A) hlm
    obtain ⟨x, rfl⟩ := toRP2_surjective q
    obtain ⟨t, rfl⟩ := (hr l x).1 hq1
    obtain ⟨u, hu, h'⟩ := exists_param (ho l) t
    refine ⟨u, fun _ => ⟨⟨hu.1.lt_of_ne ?_, hu.2⟩, by rw [h']; exact hq2⟩⟩
    rintro rfl
    rw [h0] at h'
    rw [h'] at h
    exact h hq2
  choose h hh using hit
  have uniq : ∀ l m, toRP2 (X l) ∉ A.curve m → ∀ t ∈ Ioo (0 : ℝ) 1,
      toRP2 (Γ l t) ∈ A.curve m → t = h l m := by
    intro l m hX' t ht htm
    have hlm : l ≠ m := by
      rintro rfl
      exact hX' (hX l)
    obtain ⟨hu, hum⟩ := hh l m hX'
    obtain ⟨j, hj⟩ := hi l _ _ (PseudolineArrangement.eq_of_mem hlm ((hr l _).2 ⟨t, rfl⟩) htm
      ((hr l _).2 ⟨_, rfl⟩) hum)
    have h1 : (-1 : ℝ) < j := by linarith [ht.1, hu.2]
    have h2 : (j : ℝ) < 1 := by linarith [ht.2, hu.1]
    have h3 : -1 < j := by exact_mod_cast h1
    have h4 : j < 1 := by exact_mod_cast h2
    have h5 : j = 0 := by omega
    rw [hj, h5, Int.cast_zero, add_zero]
  have h1 : ∀ l, Γ l 1 = -X l := fun l => by rw [← h0 l, ← ho l, zero_add]
  refine ⟨⟨h, fun l m => Γ l (h l m), fun l m _ => (hr l _).2 ⟨_, rfl⟩,
    fun l m hm => (hh l m hm).2, fun l m m' hm hm' hlt => ⟨?_, ?_⟩,
    fun l m m' he => by rw [he],
    fun l m m' hm hm' h' => uniq l m' hm' _ (hh l m hm).1 h', fun l m m₁ m₂ hlm hm h₁ h₂ => ?_⟩⟩
  · rw [← S.neg, ← h1]
    refine S.joined m _ _ (joinedIn_segment (hc l) (hh l m' hm').1.2.le fun t ht htm => ?_)
    rcases ht.2.eq_or_lt with rfl | h2
    · rw [h1, toRP2_neg] at htm
      exact hm htm
    · have := uniq l m hm t ⟨(hh l m' hm').1.1.trans_le ht.1, h2⟩ htm
      linarith [ht.1]
  · rw [← h0 l]
    refine (S.joined m' _ _ (joinedIn_segment (hc l) (hh l m hm).1.1.le
      fun t ht htm => ?_)).symm
    rcases ht.1.eq_or_lt with rfl | h2
    · rw [h0] at htm
      exact hm' htm
    · have := uniq l m' hm' t ⟨h2, ht.2.trans_lt (hh l m hm).1.2⟩ htm
      linarith [ht.2]
  · have off : ∀ t ∈ Ioo (0 : ℝ) 1, toRP2 (Γ l t) ∉ A.curve m := by
      intro t ht h
      obtain ⟨j, hj⟩ := hi l _ _ (PseudolineArrangement.eq_of_mem hlm ((hr l _).2 ⟨t, rfl⟩) h
        ((hr l _).2 ⟨0, rfl⟩) (by rw [h0]; exact hm))
      rw [zero_add] at hj
      rw [hj] at ht
      have h1 : 0 < j := by exact_mod_cast ht.1
      have h2 : j < 1 := by exact_mod_cast ht.2
      omega
    have con : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, u ≤ v →
        S.s m (Γ l u) = S.s m (Γ l v) := fun u hu v hv huv =>
      S.joined m _ _ (joinedIn_segment (hc l) huv fun t ht =>
        off t ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩)
    rcases le_total (h l m₁) (h l m₂) with h' | h'
    · exact con _ (hh l m₁ h₁).1 _ (hh l m₂ h₂).1 h'
    · exact (con _ (hh l m₂ h₂).1 _ (hh l m₁ h₁).1 h').symm

end ThreeVertexLineCoverPseudolineArrangements
