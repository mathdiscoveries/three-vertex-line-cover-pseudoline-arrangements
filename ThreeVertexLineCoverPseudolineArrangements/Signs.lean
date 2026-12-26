/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVertexLineCoverPseudolineArrangements.Side
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signs of the members through three centres

Fix an arrangement of at least two members that do not all pass through one point, and points `P`,
`Q` and `R` of the sphere, the centres. The members through `P` alone, through `Q` alone and through
`R` alone form three classes. The sign of a member is the product of its side function at the two
other centres. Three concurrent members, one of each class, have signs with product `-1`
(`sign_mul_of_concurrent`).

Suppose that all three classes are nonempty. Take a frame in which every member of a class starts at
its centre (`Centred`), and the factors of `exists_split`. A member of one class meets two members
of another class in an order that `order_next` and `order_prev` express by the signs and the
factors. `order_prev` needs the two members to have the same sign. `concurrent_of_rank` is the
resulting implication for rankings of the classes, and `exists_ranks` in `Count.lean` gives three
rankings that satisfy it.
-/

public section

open Set

namespace ThreeVertexLineCoverPseudolineArrangements

variable {n : ℕ} {A : PseudolineArrangement n}

/-- The member `a` passes through `P` and avoids `Q` and `R`. -/
structure Only (A : PseudolineArrangement n) (P Q R : S2) (a : Fin n) : Prop where
  on : toRP2 P ∈ A.curve a
  off : toRP2 Q ∉ A.curve a
  off' : toRP2 R ∉ A.curve a

/-- Three members have a common point. -/
@[expose] def Conc (A : PseudolineArrangement n) (a b c : Fin n) : Prop :=
  ∃ q, q ∈ A.curve a ∧ q ∈ A.curve b ∧ q ∈ A.curve c

theorem Conc.rotate {a b c : Fin n} (h : Conc A a b c) : Conc A b c a := by
  obtain ⟨q, h1, h2, h3⟩ := h
  exact ⟨q, h2, h3, h1⟩

theorem Only.ne {P Q R : S2} {a b : Fin n} (ha : Only A P Q R a) (hb : Only A Q R P b) : a ≠ b := by
  rintro rfl
  exact ha.off hb.on

namespace Sides

variable (S : Sides A)

/-- The sign of a member with respect to two points. -/
@[expose] def sg (Q R : S2) (a : Fin n) : ℝ := S.s a Q * S.s a R

theorem sg_sq {P Q R : S2} {a : Fin n} (ha : Only A P Q R a) : S.sg Q R a * S.sg Q R a = 1 := by
  rw [sg]
  linear_combination S.s a R * S.s a R * S.sq a Q ha.off + S.sq a R ha.off'

end Sides

namespace Frame

variable {S : Sides A} {X : Fin n → S2} (F : Frame S X)

/-- The exchange rule for two members met by `l`. -/
theorem exch {l m m' : Fin n} (hm : toRP2 (X l) ∉ A.curve m) (hm' : toRP2 (X l) ∉ A.curve m')
    (hne : F.h l m ≠ F.h l m') :
    S.s m (F.p l m') * S.s m' (F.p l m) = -(S.s m (X l) * S.s m' (X l)) := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨h1, h2⟩ := F.lt l m m' hm hm' h
    rw [h1, h2]
    ring
  · obtain ⟨h1, h2⟩ := F.lt l m' m hm' hm h
    rw [h1, h2]
    ring

/-- The side function tells which of two members is met first. -/
theorem order {l m m' : Fin n} (hm : toRP2 (X l) ∉ A.curve m) (hm' : toRP2 (X l) ∉ A.curve m')
    (hne : F.h l m ≠ F.h l m') :
    0 < -(S.s m (F.p l m') * S.s m (X l)) * (F.h l m' - F.h l m) := by
  have h0 := S.sq m _ hm
  rcases lt_or_gt_of_ne hne with h | h
  · rw [(F.lt l m m' hm hm' h).1]
    have e : -(-S.s m (X l) * S.s m (X l)) * (F.h l m' - F.h l m) =
        S.s m (X l) * S.s m (X l) * (F.h l m' - F.h l m) := by ring
    rw [e, h0]
    linarith
  · rw [(F.lt l m' m hm' hm h).2, h0]
    linarith

/-- The sign that relates the two lifts of the common point of two members. -/
@[expose] noncomputable def e (l m : Fin n) : ℝ := by
  classical exact if F.p l m = F.p m l then 1 else -1

theorem e_sq (l m : Fin n) : F.e l m * F.e l m = 1 := by
  unfold e
  split_ifs <;> norm_num

theorem e_comm (l m : Fin n) : F.e l m = F.e m l := by
  unfold e
  simp only [eq_comm]

theorem toRP2_p {l m : Fin n} (hlm : l ≠ m) (hm : toRP2 (X l) ∉ A.curve m)
    (hl : toRP2 (X m) ∉ A.curve l) : toRP2 (F.p l m) = toRP2 (F.p m l) :=
  PseudolineArrangement.eq_of_mem hlm (F.left l m hm) (F.right l m hm) (F.right m l hl)
    (F.left m l hl)

theorem e_spec {l m : Fin n} (hlm : l ≠ m) (hm : toRP2 (X l) ∉ A.curve m)
    (hl : toRP2 (X m) ∉ A.curve l) (k : Fin n) :
    S.s k (F.p l m) = F.e l m * S.s k (F.p m l) := by
  unfold e
  split_ifs with h
  · rw [h, one_mul]
  · rcases toRP2_eq_iff.1 (F.toRP2_p hlm hm hl) with h' | h'
    · exact absurd h' h
    · rw [h', S.neg]
      ring

/-- Two distinct members through a point off `l`, neither through the starting point `X l`, are met
by `l` at different parameters. -/
theorem h_ne {l m m' : Fin n} {z : S2} (hmm : m ≠ m') (hz : toRP2 z ∈ A.curve m)
    (hz' : toRP2 z ∈ A.curve m') (hzl : toRP2 z ∉ A.curve l) (hm : toRP2 (X l) ∉ A.curve m)
    (hm' : toRP2 (X l) ∉ A.curve m') : F.h l m ≠ F.h l m' := by
  intro h
  have h1 := F.right l m' hm'
  rw [← F.eq _ _ _ h] at h1
  have h2 := PseudolineArrangement.eq_of_mem hmm (F.right l m hm) h1 hz hz'
  exact hzl (h2 ▸ F.left l m hm)

theorem h_eq_of_conc {a b c : Fin n} (hca : c ≠ a) (ha : toRP2 (X c) ∉ A.curve a)
    (hb : toRP2 (X c) ∉ A.curve b) (h : Conc A a b c) : F.h c a = F.h c b := by
  obtain ⟨q, h1, h2, h3⟩ := h
  refine F.inj c a b ha hb ?_
  rw [PseudolineArrangement.eq_of_mem hca (F.left c a ha) (F.right c a ha) h3 h1]
  exact h2

theorem conc_of_h_eq {a b c : Fin n} (ha : toRP2 (X c) ∉ A.curve a)
    (hb : toRP2 (X c) ∉ A.curve b) (h : F.h c a = F.h c b) : Conc A a b c := by
  refine ⟨_, F.right c a ha, ?_, F.left c a ha⟩
  rw [F.eq _ _ _ h]
  exact F.right c b hb

end Frame

/-- A member that avoids a given point. -/
theorem exists_avoiding (hA : ¬ A.IsPencil) (q : RP2) : ∃ d, q ∉ A.curve d := by
  by_contra! h
  exact hA ⟨q, h⟩

/-- Concurrent members, one through each centre alone, have signs with product `-1`. -/
theorem sign_mul_of_concurrent (S : Sides A) (hn : 2 ≤ n) (hA : ¬ A.IsPencil) {P Q R : S2}
    {a b c : Fin n} (ha : Only A P Q R a) (hb : Only A Q R P b) (hc : Only A R P Q c)
    (h : Conc A a b c) : S.sg Q R a * S.sg R P b * S.sg P Q c = -1 := by
  obtain ⟨q, qa, qb, qc⟩ := h
  obtain ⟨z, rfl⟩ := toRP2_surjective q
  have hab := ha.ne hb
  have hbc := hb.ne hc
  have hca := hc.ne ha
  obtain ⟨d, hd⟩ := exists_avoiding hA (toRP2 z)
  have hda : d ≠ a := by rintro rfl; exact hd qa
  have hdb : d ≠ b := by rintro rfl; exact hd qb
  have hdc : d ≠ c := by rintro rfl; exact hd qc
  -- a starting point on `d` off the three members
  obtain ⟨x, hxd, hx⟩ : ∃ x : S2, toRP2 x ∈ A.curve d ∧
      (toRP2 x ∉ A.curve a ∧ toRP2 x ∉ A.curve b ∧ toRP2 x ∉ A.curve c) := by
    have fin : ∀ k, d ≠ k → (A.curve d ∩ A.curve k).Finite := fun k hk =>
      Set.Subsingleton.finite fun p hp q hq =>
        PseudolineArrangement.eq_of_mem hk hp.1 hp.2 hq.1 hq.2
    obtain ⟨p, hp, hp'⟩ := (A.infinite_curve hn d).exists_notMem_finite
      (((fin a hda).union (fin b hdb)).union (fin c hdc))
    obtain ⟨x, rfl⟩ := toRP2_surjective p
    refine ⟨x, hp, fun h => hp' (Or.inl (Or.inl ⟨hp, h⟩)), fun h => hp' (Or.inl (Or.inr ⟨hp, h⟩)),
      fun h => hp' (Or.inr ⟨hp, h⟩)⟩
  have base : ∀ l, ∃ y : S2, toRP2 y ∈ A.curve l ∧ (l = d → y = x) := by
    intro l
    by_cases hl : l = d
    · subst hl
      exact ⟨x, hxd, fun _ => rfl⟩
    · obtain ⟨p, hp⟩ := (A.infinite_curve hn l).nonempty
      obtain ⟨y, rfl⟩ := toRP2_surjective p
      exact ⟨y, hp, fun h => absurd h hl⟩
  choose X hX hXd using base
  obtain ⟨F⟩ := exists_frame S hn X hX
  obtain ⟨ka, kb, kc⟩ := hx
  rw [← hXd d rfl] at ka kb kc
  have E1 := F.exch ka kb (F.h_ne hab qa qb hd ka kb)
  have E2 := F.exch kb kc (F.h_ne hbc qb qc hd kb kc)
  have E3 := F.exch kc ka (F.h_ne hca qc qa hd kc ka)
  have off : ∀ k, toRP2 (X d) ∉ A.curve k → toRP2 (F.p d k) ≠ toRP2 z := by
    intro k hk h
    exact hd (h ▸ F.left d k hk)
  have ne : ∀ (Y : S2) (k : Fin n), toRP2 z ∈ A.curve k → toRP2 Y ∉ A.curve k →
      toRP2 Y ≠ toRP2 z := by
    intro Y k h1 h2 h
    exact h2 (h ▸ h1)
  have G1 := S.pair_const hn hab hca.symm qa qb qc (F.right d a ka) ha.on (off a ka)
    (ne P b qb hb.off')
  have G2 := S.pair_const hn hbc hab.symm qb qc qa (F.right d b kb) hb.on (off b kb)
    (ne Q a qa ha.off)
  have G3 := S.pair_const hn hca hbc.symm qc qa qb (F.right d c kc) hc.on (off c kc)
    (ne R a qa ha.off')
  have sa := S.sq a _ ka
  have sb := S.sq b _ kb
  have sc := S.sq c _ kc
  have e1 : S.sg Q R a * S.sg R P b * S.sg P Q c =
      (S.s b P * S.s c P) * (S.s c Q * S.s a Q) * (S.s a R * S.s b R) := by
    simp only [Sides.sg]
    ring
  rw [e1, ← G1, ← G2, ← G3]
  calc _ = (S.s a (F.p d b) * S.s b (F.p d a)) * (S.s b (F.p d c) * S.s c (F.p d b)) *
        (S.s c (F.p d a) * S.s a (F.p d c)) := by ring
    _ = -((S.s a (X d) * S.s a (X d)) * (S.s b (X d) * S.s b (X d)) *
        (S.s c (X d) * S.s c (X d))) := by rw [E1, E2, E3]; ring
    _ = -1 := by rw [sa, sb, sc]; norm_num

/-- The setting of the sign computation: a frame whose members in the three classes start at the
centres. -/
structure Centred {S : Sides A} {X : Fin n → S2} (F : Frame S X) (P Q R : S2) : Prop where
  hn : 2 ≤ n
  hA : ¬ A.IsPencil
  xa : ∀ a, Only A P Q R a → X a = P
  xb : ∀ b, Only A Q R P b → X b = Q
  xc : ∀ c, Only A R P Q c → X c = R

namespace Centred

variable {S : Sides A} {X : Fin n → S2} {F : Frame S X} {P Q R : S2} (C : Centred F P Q R)
include C

theorem rotate : Centred F Q R P := ⟨C.hn, C.hA, C.xb, C.xc, C.xa⟩

theorem ab {a b : Fin n} (ha : Only A P Q R a) (hb : Only A Q R P b) :
    toRP2 (X a) ∉ A.curve b := by
  rw [C.xa a ha]
  exact hb.off'

theorem ba {a b : Fin n} (ha : Only A P Q R a) (hb : Only A Q R P b) :
    toRP2 (X b) ∉ A.curve a := by
  rw [C.xb b hb]
  exact ha.off

/-- The product of the three signs of intersection. -/
theorem triple {a b c : Fin n} (ha : Only A P Q R a) (hb : Only A Q R P b) (hc : Only A R P Q c) :
    F.e a b * F.e b c * F.e c a = -(S.sg Q R a * S.sg R P b * S.sg P Q c) := by
  have C' := C.rotate
  have C'' := C'.rotate
  have kab := C.ab ha hb
  have kba := C.ba ha hb
  have kbc := C'.ab hb hc
  have kcb := C'.ba hb hc
  have kca := C''.ab hc ha
  have kac := C''.ba hc ha
  have hab := ha.ne hb
  have hbc := hb.ne hc
  have hca := hc.ne ha
  have s1 := F.e_spec hab kab kba
  have s2 := F.e_spec hbc kbc kcb
  have s3 := F.e_spec hca kca kac
  by_cases h : Conc A a b c
  · rw [sign_mul_of_concurrent S C.hn C.hA ha hb hc h, neg_neg]
    have h1 := F.eq _ _ _ (F.h_eq_of_conc hca kca kcb h)
    have h2 := F.eq _ _ _ (F.h_eq_of_conc hab kab kac h.rotate)
    have h3 := F.eq _ _ _ (F.h_eq_of_conc hbc kbc kba h.rotate.rotate)
    obtain ⟨d, hd⟩ := exists_avoiding C.hA (toRP2 (F.p a b))
    have h4 := S.sq d _ hd
    have h5 : S.s d (F.p a b) = F.e a b * F.e b c * F.e c a * S.s d (F.p a b) := by
      conv_lhs => rw [s1, ← h3, s2, ← h1, s3, ← h2]
      ring
    linear_combination (-S.s d (F.p a b)) * h5 + (1 - F.e a b * F.e b c * F.e c a) * h4
  · have n1 : F.h a b ≠ F.h a c := fun h' => h (F.conc_of_h_eq kab kac h').rotate.rotate
    have n2 : F.h b c ≠ F.h b a := fun h' => h (F.conc_of_h_eq kbc kba h').rotate
    have n3 : F.h c a ≠ F.h c b := fun h' => h (F.conc_of_h_eq kca kcb h')
    have E1 := F.exch kab kac n1
    have E2 := F.exch kbc kba n2
    have E3 := F.exch kca kcb n3
    rw [C.xa a ha] at E1
    rw [C.xb b hb] at E2
    rw [C.xc c hc] at E3
    -- the third member is off the common point of the two others
    have o1 : toRP2 (F.p b a) ∉ A.curve c := fun h' =>
      h ⟨_, F.right b a kba, F.left b a kba, h'⟩
    have o2 : toRP2 (F.p c b) ∉ A.curve a := fun h' =>
      h ⟨_, h', F.right c b kcb, F.left c b kcb⟩
    have o3 : toRP2 (F.p a c) ∉ A.curve b := fun h' =>
      h ⟨_, F.left a c kac, h', F.right a c kac⟩
    have q1 := S.sq c _ o1
    have q2 := S.sq a _ o2
    have q3 := S.sq b _ o3
    rw [s1 c] at E1
    rw [s2 a] at E2
    rw [s3 b] at E3
    simp only [Sides.sg]
    calc F.e a b * F.e b c * F.e c a = F.e a b * F.e b c * F.e c a *
          ((S.s c (F.p b a) * S.s c (F.p b a)) * (S.s a (F.p c b) * S.s a (F.p c b)) *
          (S.s b (F.p a c) * S.s b (F.p a c))) := by rw [q1, q2, q3]; ring
      _ = (S.s b (F.p a c) * (F.e a b * S.s c (F.p b a))) *
          (S.s c (F.p b a) * (F.e b c * S.s a (F.p c b))) *
          (S.s a (F.p c b) * (F.e c a * S.s b (F.p a c))) := by ring
      _ = _ := by rw [E1, E2, E3]; ring

/-- For two members of the first class, the product of the signs of intersection with a member of
the second class does not depend on that member. -/
theorem bipartite {a a' b b' : Fin n} (ha : Only A P Q R a) (ha' : Only A P Q R a')
    (hb : Only A Q R P b) (hb' : Only A Q R P b') :
    F.e a b * F.e a' b = F.e a b' * F.e a' b' := by
  by_cases haa : a = a'
  · subst haa
    rw [F.e_sq, F.e_sq]
  have key : ∀ b, Only A Q R P b → F.e a b * F.e a' b *
      (S.s a (F.p a' b) * S.s a' (F.p a b)) = -(S.s a Q * S.s a' Q) := by
    intro b hb
    have E := F.exch (C.ba ha hb) (C.ba ha' hb)
      (F.h_ne haa ha.on ha'.on hb.off' (C.ba ha hb) (C.ba ha' hb))
    rw [C.xb b hb, F.e_spec (ha.ne hb).symm (C.ba ha hb) (C.ab ha hb) a',
      F.e_spec (ha'.ne hb).symm (C.ba ha' hb) (C.ab ha' hb) a, F.e_comm b a, F.e_comm b a'] at E
    linear_combination E
  have k1 := key b hb
  have k2 := key b' hb'
  have c1 := F.const a' a b b' (Ne.symm haa) (by rw [C.xa a' ha']; exact ha.on) (C.ab ha' hb)
    (C.ab ha' hb')
  have c2 := F.const a a' b b' haa (by rw [C.xa a ha]; exact ha'.on) (C.ab ha hb) (C.ab ha hb')
  have off : ∀ {x y}, Only A P Q R x → Only A P Q R y → x ≠ y →
      toRP2 (F.p x b) ∉ A.curve y := by
    intro x y hx hy hxy h
    have := PseudolineArrangement.eq_of_mem hxy (F.left x b (C.ab hx hb)) h hx.on hy.on
    exact hb.off' (this ▸ F.right x b (C.ab hx hb))
  have q1 := S.sq a _ (off ha' ha (Ne.symm haa))
  have q2 := S.sq a' _ (off ha ha' haa)
  rw [← c1, ← c2] at k2
  have h : (F.e a b * F.e a' b - F.e a b' * F.e a' b') *
      (S.s a (F.p a' b) * S.s a' (F.p a b)) = 0 := by linear_combination k1 - k2
  have h0 : S.s a (F.p a' b) * S.s a' (F.p a b) ≠ 0 := by
    intro h0
    have : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = (S.s a (F.p a' b) * S.s a (F.p a' b)) *
            (S.s a' (F.p a b) * S.s a' (F.p a b)) := by rw [q1, q2]; norm_num
        _ = (S.s a (F.p a' b) * S.s a' (F.p a b)) * (S.s a (F.p a' b) * S.s a' (F.p a b)) := by
            ring
        _ = 0 := by rw [h0]; norm_num
    exact one_ne_zero this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right h0)

/-- The signs of intersection split into factors that belong to the members. -/
theorem exists_split {b₀ c₀ : Fin n} (hb₀ : Only A Q R P b₀)
    (hc₀ : Only A R P Q c₀) : ∃ u v w : Fin n → ℝ,
      (∀ a b, Only A P Q R a → Only A Q R P b → F.e a b = -(S.sg R P b * u a * v b)) ∧
      (∀ b c, Only A Q R P b → Only A R P Q c → F.e b c = -(S.sg P Q c * v b * w c)) ∧
      ∀ c a, Only A R P Q c → Only A P Q R a → F.e c a = -(S.sg Q R a * w c * u a) := by
  have C' := C.rotate
  have C'' := C'.rotate
  have τ := S.sg_sq hc₀
  refine ⟨fun a => -(S.sg Q R a * F.e c₀ a), fun b => -(S.sg P Q c₀ * F.e b c₀),
    fun c => S.sg P Q c * S.sg P Q c₀ * F.e b₀ c₀ * F.e b₀ c, fun a b ha hb => ?_, fun b c hb hc => ?_, fun c a hc ha => ?_⟩
  · have h := C.triple ha hb hc₀
    have e1 := F.e_sq b c₀
    have e2 := F.e_sq c₀ a
    calc F.e a b = F.e a b * (F.e b c₀ * F.e b c₀) * (F.e c₀ a * F.e c₀ a) := by
          rw [e1, e2]; ring
      _ = (F.e a b * F.e b c₀ * F.e c₀ a) * (F.e b c₀ * F.e c₀ a) := by ring
      _ = _ := by rw [h]; ring
  · have h := C'.bipartite hb hb₀ hc hc₀
    have e1 := F.e_sq b₀ c
    have σ := S.sg_sq hc
    calc F.e b c = (F.e b c * F.e b₀ c) * F.e b₀ c * 1 * 1 := by
          linear_combination (-F.e b c) * e1
      _ = (F.e b c₀ * F.e b₀ c₀) * F.e b₀ c * (S.sg P Q c * S.sg P Q c) *
          (S.sg P Q c₀ * S.sg P Q c₀) := by rw [h, σ, τ]
      _ = _ := by ring
  · have h := C.triple ha hb₀ hc
    have h' := C.triple ha hb₀ hc₀
    have e1 := F.e_sq a b₀
    have e2 := F.e_sq b₀ c
    have e3 := F.e_sq c₀ a
    have e4 := F.e_sq b₀ c₀
    have σa := S.sg_sq ha
    have σb := S.sg_sq hb₀
    -- divide the two products
    have k1 : F.e c a = -(S.sg Q R a * S.sg R P b₀ * S.sg P Q c) * F.e a b₀ * F.e b₀ c := by
      rw [← h]
      linear_combination (-F.e c a * (F.e b₀ c * F.e b₀ c)) * e1 - F.e c a * e2
    have k2 : F.e a b₀ = -(S.sg Q R a * S.sg R P b₀ * S.sg P Q c₀) * F.e b₀ c₀ * F.e c₀ a := by
      rw [← h']
      linear_combination (-F.e a b₀ * (F.e c₀ a * F.e c₀ a)) * e4 - F.e a b₀ * e3
    rw [k1, k2]
    calc _ = (S.sg R P b₀ * S.sg R P b₀) * ((S.sg Q R a * S.sg Q R a) * S.sg P Q c *
          S.sg P Q c₀ * F.e b₀ c₀ * F.e c₀ a * F.e b₀ c) := by ring
      _ = _ := by rw [σb]; ring

/-- The order in which a member `b` of the second class meets two members `a`, `a'` of the first
class, in terms of the signs. `order_prev` gives the order for a member of the third class when `a`
and `a'` have the same sign. -/
theorem order_next {u v : Fin n → ℝ}
    (huv : ∀ a b, Only A P Q R a → Only A Q R P b → F.e a b = -(S.sg R P b * u a * v b))
    {a a' b : Fin n} (ha : Only A P Q R a) (ha' : Only A P Q R a') (haa : a ≠ a')
    (hb : Only A Q R P b) :
    0 < u a' * S.s a (F.p a' b) * S.s a Q * (S.sg R P b * v b * F.h b a' - S.sg R P b * v b *
      F.h b a) := by
  have h := F.order (C.ba ha hb) (C.ba ha' hb)
    (F.h_ne haa ha.on ha'.on hb.off' (C.ba ha hb) (C.ba ha' hb))
  rw [C.xb b hb, F.e_spec (ha'.ne hb).symm (C.ba ha' hb) (C.ab ha' hb), F.e_comm b a',
    huv a' b ha' hb] at h
  linarith [h]

theorem order_prev {u w : Fin n → ℝ}
    (hwu : ∀ c a, Only A R P Q c → Only A P Q R a → F.e c a = -(S.sg Q R a * w c * u a))
    {a a' c : Fin n} (ha : Only A P Q R a) (ha' : Only A P Q R a') (haa : a ≠ a')
    (hc : Only A R P Q c) (hs : S.sg Q R a = S.sg Q R a') :
    0 < u a' * S.s a (F.p a' c) * S.s a Q * w c * (F.h c a' - F.h c a) := by
  have C'' := C.rotate.rotate
  have h := F.order (C''.ab hc ha) (C''.ab hc ha')
    (F.h_ne haa ha.on ha'.on hc.off (C''.ab hc ha) (C''.ab hc ha'))
  rw [C.xc c hc, F.e_spec (hc.ne ha') (C''.ab hc ha') (C''.ba hc ha'),
    hwu c a' hc ha', ← hs, Sides.sg] at h
  have q := S.sq a R ha.off'
  calc 0 < _ := h
    _ = u a' * S.s a (F.p a' c) * S.s a Q * w c * (F.h c a' - F.h c a) *
        (S.s a R * S.s a R) := by ring
    _ = _ := by rw [q, mul_one]

/-- Members `a`, `a'` of the first class with the same sign and members `b`, `b'` of the second
class are given, and `c` belongs to the third class. If `c` passes through the common point of
`a` and `b'` and through that of `a'` and `b`, and the rankings order the two pairs in the sense
prescribed by the sign of `c`, then `c` passes through the common point of `a` and `b`. -/
theorem concurrent_of_rank {u v w : Fin n → ℝ} {b₀ c₀ : Fin n} (hb₀ : Only A Q R P b₀)
    (hc₀ : Only A R P Q c₀)
    (huv : ∀ a b, Only A P Q R a → Only A Q R P b → F.e a b = -(S.sg R P b * u a * v b))
    (hvw : ∀ b c, Only A Q R P b → Only A R P Q c → F.e b c = -(S.sg P Q c * v b * w c))
    (hwu : ∀ c a, Only A R P Q c → Only A P Q R a → F.e c a = -(S.sg Q R a * w c * u a))
    {a a' b b' c : Fin n} (ha : Only A P Q R a) (ha' : Only A P Q R a') (hb : Only A Q R P b)
    (hb' : Only A Q R P b') (hc : Only A R P Q c) (hs : S.sg Q R a = S.sg Q R a')
    (h1 : Conc A a b' c) (h2 : Conc A a' b c)
    (hr : 0 ≤ (S.sg R P b₀ * v b₀ * F.h b₀ a' - S.sg R P b₀ * v b₀ * F.h b₀ a) *
      (S.sg P Q c * (S.sg P Q c₀ * w c₀ * F.h c₀ b' - S.sg P Q c₀ * w c₀ * F.h c₀ b))) :
    Conc A a b c := by
  have C' := C.rotate
  have C'' := C'.rotate
  by_cases haa : a = a'
  · subst haa
    exact h2
  by_cases hbb : b = b'
  · subst hbb
    exact h1
  have e1 := F.h_eq_of_conc (hc.ne ha) (C''.ab hc ha) (C'.ba hb' hc) h1
  have e2 := F.h_eq_of_conc (hc.ne ha') (C''.ab hc ha') (C'.ba hb hc) h2
  exfalso
  have o1 := C.order_next huv ha ha' haa hb₀
  have o2 := C.order_prev hwu ha ha' haa hc hs
  have o3 := C'.order_next hvw hb hb' hbb hc₀
  have o4 := C'.order_next hvw hb hb' hbb hc
  rw [F.const a' a c b₀ (Ne.symm haa) (by rw [C.xa a' ha']; exact ha.on) (C''.ba hc ha')
    (C.ab ha' hb₀)] at o2
  rw [F.const b' b c c₀ (Ne.symm hbb) (by rw [C.xb b' hb']; exact hb.on) (C'.ab hb' hc)
    (C'.ab hb' hc₀)] at o4
  rw [← e1, ← e2] at o4
  have p1 := mul_pos o1 o2
  have p2 := mul_pos o3 o4
  have p3 := mul_pos p1 p2
  -- the two parameters of `c` occur with opposite signs
  set r := S.sg R P b₀ * v b₀ * F.h b₀ a' - S.sg R P b₀ * v b₀ * F.h b₀ a
  set r' := S.sg P Q c₀ * w c₀ * F.h c₀ b' - S.sg P Q c₀ * w c₀ * F.h c₀ b
  set k := u a' * S.s a (F.p a' b₀) * S.s a Q
  set k' := v b' * S.s b (F.p b' c₀) * S.s b R
  have p4 : k * r * (k * w c * (F.h c a' - F.h c a)) *
      (k' * r' * (k' * (S.sg P Q c * w c * F.h c a - S.sg P Q c * w c * F.h c a'))) =
      -((r * (S.sg P Q c * r')) * (k * k' * w c * (F.h c a' - F.h c a)) ^ 2) := by ring
  rw [p4] at p3
  have := mul_nonneg hr (sq_nonneg (k * k' * w c * (F.h c a' - F.h c a)))
  linarith

end Centred

end ThreeVertexLineCoverPseudolineArrangements
