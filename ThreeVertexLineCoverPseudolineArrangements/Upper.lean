/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVertexLineCoverPseudolineArrangements.Count
public import ThreeVertexLineCoverPseudolineArrangements.Arith
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The upper bound

In an arrangement that is not a pencil and has at most `K` vertices on every member, at most
`2 * K + 1` members pass through at least one of three given distinct vertices, at most `2 * K` when
`K` is odd, and at most three when `K = 2`.
-/

public section

open Set

namespace ThreeVertexLineCoverPseudolineArrangements

variable {n : ℕ} {A : PseudolineArrangement n}

/-! ## Signs as booleans -/

/-- The sign named by a boolean. -/
@[expose] def sgn (s : Bool) : ℝ := bif s then 1 else -1

theorem sgn_mul (s t : Bool) : sgn s * sgn t * sgn (xor s t) = -1 := by
  cases s <;> cases t <;> simp [sgn]

theorem sgn_not (s : Bool) : sgn (!s) = -sgn s := by cases s <;> simp [sgn]

theorem sgn_sq (s : Bool) : sgn s * sgn s = 1 := by cases s <;> simp [sgn]

theorem sgn_beq (l u : Bool) : sgn (l == u) = sgn l * sgn u := by
  cases l <;> cases u <;> simp [sgn]

theorem sum_sgn (f : ℝ → ℕ) (u : Bool) : f 1 + f (-1) = f (sgn u) + f (sgn (!u)) := by
  cases u <;> simp [sgn, add_comm]

theorem exists_sgn (S : Sides A) {P Q R : S2} {a : Fin n} (ha : Only A P Q R a) :
    ∃ s, S.sg Q R a = sgn s := by
  rcases sg_eq_or S ha with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

/-- A nonempty class has a lowest and a highest member. -/
theorem exists_marks {X : Finset (Fin n)} (hX : X.Nonempty) (r : Fin n → ℝ) :
    ∃ m : Bool → Fin n, ∀ l, m l ∈ X ∧ ∀ x ∈ X, 0 ≤ sgn l * (r x - r (m l)) := by
  obtain ⟨x, hx, hx'⟩ := X.exists_min_image r hX
  obtain ⟨y, hy, hy'⟩ := X.exists_max_image r hX
  refine ⟨fun l => bif l then x else y, fun l => ?_⟩
  cases l
  · refine ⟨hy, fun z hz => ?_⟩
    have := hy' z hz
    simp only [sgn, Bool.cond_false]
    linarith
  · refine ⟨hx, fun z hz => ?_⟩
    have := hx' z hz
    simp only [sgn, Bool.cond_true]
    linarith

theorem pair_marks (S : Sides A) (hn : 2 ≤ n) (hA : ¬ A.IsPencil) {P Q R : S2} {r r' : Fin n → ℝ}
    (hr : RankProp S P Q R r r') {s t : Bool} {m m' : Bool → Fin n}
    (hm : ∀ l, m l ∈ cs S P Q R (sgn s) ∧ ∀ x ∈ cs S P Q R (sgn s), 0 ≤ sgn l * (r x - r (m l)))
    (hm' : ∀ l, m' l ∈ cs S Q R P (sgn t) ∧
      ∀ x ∈ cs S Q R P (sgn t), 0 ≤ sgn l * (r' x - r' (m' l))) (l : Bool) :
    tn S P Q R (m l) (sgn t) + tn S Q R P (m' (l == xor s t)) (sgn (xor s t)) ≤
      (cs S R P Q (sgn (xor s t))).card + 1 := by
  refine pair_le S hn hA hr (sgn_mul s t) (hm l).1 (hm' _).1 fun a' ha' b' hb' => ?_
  have h := mul_nonneg ((hm l).2 a' ha') ((hm' (l == xor s t)).2 b' hb')
  rw [sgn_beq] at h
  have e := sgn_sq l
  calc (0 : ℝ) ≤ _ := h
    _ = _ := by
      linear_combination (r a' - r (m l)) * (sgn (xor s t) *
        (r' b' - r' (m' (l == xor s t)))) * e

/-! ## Counting the classes -/

open Classical in
/-- The members through `P`, `Q` and `R`. -/
@[expose] noncomputable def through (A : PseudolineArrangement n) (P Q R : S2) : Finset (Fin n) :=
  Finset.univ.filter fun a => toRP2 P ∈ A.curve a ∧ toRP2 Q ∈ A.curve a ∧ toRP2 R ∈ A.curve a

theorem only_iff {P Q R : S2} {a : Fin n} : Only A P Q R a ↔
    toRP2 P ∈ A.curve a ∧ toRP2 Q ∉ A.curve a ∧ toRP2 R ∉ A.curve a :=
  ⟨fun h => ⟨h.on, h.off, h.off'⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem card_meeting {P Q R : S2} {T : Finset RP2}
    (hT : ∀ p, p ∈ T ↔ p = toRP2 P ∨ p = toRP2 Q ∨ p = toRP2 R) :
    (A.linesMeeting T).ncard =
      (cl A P Q R).card + (cl A Q R P).card + (cl A R P Q).card +
        ((both A P Q R).card + (both A Q R P).card + (both A R P Q).card) +
          (through A P Q R).card := by
  classical
  have h : A.linesMeeting T = ((Finset.univ.filter fun a =>
      toRP2 P ∈ A.curve a ∨ toRP2 Q ∈ A.curve a ∨ toRP2 R ∈ A.curve a : Finset (Fin n)) :
        Set (Fin n)) := by
    ext a
    simp [PseudolineArrangement.linesMeeting, hT]
  rw [h, Set.ncard_coe_finset]
  simp only [cl, both, through, only_iff, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : toRP2 P ∈ A.curve a <;> by_cases h2 : toRP2 Q ∈ A.curve a <;>
    by_cases h3 : toRP2 R ∈ A.curve a <;> simp [h1, h2, h3]

theorem card_degree (hA : ¬ A.IsPencil) {K : ℕ} (hK : ∀ i, A.vertsOn i ≤ K) (P Q R : S2) :
    (cl A P Q R).card + (both A Q R P).card + (both A R P Q).card + (through A P Q R).card ≤ K := by
  classical
  obtain ⟨i, hi⟩ := exists_card_le (L := Finset.univ.filter fun a => toRP2 P ∈ A.curve a) hA
    (toRP2 P) (by simp)
  refine le_trans (le_of_eq ?_) (hi.trans (hK i))
  simp only [cl, both, through, only_iff, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : toRP2 P ∈ A.curve a <;> by_cases h2 : toRP2 Q ∈ A.curve a <;>
    by_cases h3 : toRP2 R ∈ A.curve a <;> simp [h1, h2, h3]

theorem card_joining {P Q R : S2} (hQR : toRP2 Q ≠ toRP2 R) :
    (both A P Q R).card + (through A P Q R).card ≤ 1 := by
  classical
  have h : (Finset.univ.filter fun a => toRP2 Q ∈ A.curve a ∧ toRP2 R ∈ A.curve a :
      Finset (Fin n)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_contra hab
    exact hQR (PseudolineArrangement.eq_of_mem hab ha.1 hb.1 ha.2 hb.2)
  refine le_trans (le_of_eq ?_) h
  simp only [both, through, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : toRP2 P ∈ A.curve a <;> by_cases h2 : toRP2 Q ∈ A.curve a <;>
    by_cases h3 : toRP2 R ∈ A.curve a <;> simp [h1, h2, h3]

theorem through_rotate (P Q R : S2) : through A Q R P = through A P Q R := by
  classical
  ext a
  simp only [through, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-! ## The bound -/

/-- If one sign does not occur in the class of `P` and there are members of the other two classes
that could meet in a triple point, one pair of extreme members gives the bound. -/
theorem one_sided (S : Sides A) (hn : 2 ≤ n) (hA : ¬ A.IsPencil) {K : ℕ}
    (hK : ∀ i, A.vertsOn i ≤ K) {P Q R : S2} (hPQ : toRP2 P ≠ toRP2 Q) (hRP : toRP2 R ≠ toRP2 P)
    (hQ : toRP2 Q ∈ A.vertexSet) (hR : toRP2 R ∈ A.vertexSet) {r r' : Fin n → ℝ}
    (hr : RankProp S Q R P r r') {t u : Bool} (h0 : cs S P Q R (sgn (!xor t u)) = ∅)
    (ht : (cs S Q R P (sgn t)).Nonempty) (hu : (cs S R P Q (sgn u)).Nonempty) :
    1 + (both A Q R P).card + (both A R P Q).card + (cl A P Q R).card + (cl A Q R P).card +
      (cl A R P Q).card ≤ 2 * K := by
  classical
  obtain ⟨m, hm⟩ := exists_marks ht r
  obtain ⟨m', hm'⟩ := exists_marks hu r'
  have h := pair_marks S hn hA hr hm hm' true
  obtain ⟨hb, hbt⟩ := mem_cs.1 (hm true).1
  obtain ⟨hc, -⟩ := mem_cs.1 (hm' (true == xor t u)).1
  have h1 := verts_ge S hRP hQ hb
  have h2 := verts_ge S hPQ hR hc
  rw [add_assoc (A.vertsOn _), sum_sgn _ u] at h1
  rw [add_assoc (A.vertsOn _), sum_sgn _ (xor t u)] at h2
  have z1 : tn S Q R P (m true) (sgn (!u)) = 0 := by
    rw [tn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro c hc ⟨a, ha, hac⟩
    obtain ⟨hc, hcu⟩ := mem_cs.1 hc
    have hs := sg_eq_of_conc S hn hA (u := sgn (!xor t u)) (by
      have := sgn_mul t u
      rw [sgn_not, sgn_not]
      linear_combination this) hb hc ha hac hbt hcu
    exact Finset.notMem_empty a (h0 ▸ mem_cs.2 ⟨ha, hs⟩)
  have z2 : tn S R P Q (m' (true == xor t u)) (sgn (!xor t u)) = 0 := by
    rw [tn, h0]
    simp
  have e := card_cl S P Q R
  rw [sum_sgn (fun s => (cs S P Q R s).card) (xor t u), h0, Finset.card_empty] at e
  have k1 := hK (m true)
  have k2 := hK (m' (true == xor t u))
  omega

theorem tn_eq_zero (S : Sides A) {P Q R : S2} {a : Fin n}
    (h : ∀ b c, Only A Q R P b → Only A R P Q c → ¬ Conc A a b c) (s : ℝ) :
    tn S P Q R a s = 0 := by
  classical
  rw [tn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro b hb ⟨c, hc, hbc⟩
  exact h b c (mem_cs.1 hb).1 hc hbc

/-- If a member passes through all three centres, the sign is constant on each class. -/
theorem through_eq_empty (S : Sides A) (hn : 2 ≤ n) {P Q R : S2} (hPQ : toRP2 P ≠ toRP2 Q)
    (hRP : toRP2 R ≠ toRP2 P) (h : ∀ s, (cs S P Q R (sgn s)).Nonempty) :
    through A P Q R = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro l hl
  simp only [through, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  obtain ⟨a, ha⟩ := h true
  obtain ⟨a', ha'⟩ := h false
  obtain ⟨ha, has⟩ := mem_cs.1 ha
  obtain ⟨ha', has'⟩ := mem_cs.1 ha'
  have hla : l ≠ a := by
    rintro rfl
    exact ha.off hl.2.1
  have hla' : l ≠ a' := by
    rintro rfl
    exact ha'.off hl.2.1
  have k := S.pair_const hn hla hla' hl.1 ha.on ha'.on hl.2.1 hl.2.2 hPQ.symm hRP
  have k1 := S.sq a R ha.off'
  have k2 := S.sq a' R ha'.off'
  simp only [Sides.sg, sgn, Bool.cond_true, Bool.cond_false] at has has'
  have : (1 : ℝ) = -1 := by
    linear_combination S.s a' Q * S.s a' R * has + has' - S.s a R * S.s a' R * k -
      S.s a' R * S.s a' R * k1 - k2
  norm_num at this

/-- The bound for three distinct vertices. -/
theorem card_meeting_le (hn : 2 ≤ n) (hA : ¬ A.IsPencil) {K : ℕ} (hK : ∀ i, A.vertsOn i ≤ K)
    {P Q R : S2} (hPQ : toRP2 P ≠ toRP2 Q) (hQR : toRP2 Q ≠ toRP2 R) (hRP : toRP2 R ≠ toRP2 P)
    (hP : toRP2 P ∈ A.vertexSet) (hQ : toRP2 Q ∈ A.vertexSet) (hR : toRP2 R ∈ A.vertexSet)
    {T : Finset RP2} (hT : ∀ p, p ∈ T ↔ p = toRP2 P ∨ p = toRP2 Q ∨ p = toRP2 R) :
    (A.linesMeeting T).ncard ≤ 2 * K + 1 ∧
      (K % 2 = 1 → (A.linesMeeting T).ncard ≤ 2 * K) := by
  classical
  obtain ⟨S⟩ := A.exists_sides hn
  rw [card_meeting hT]
  have d1 := card_degree hA hK P Q R
  have d2 := card_degree hA hK Q R P
  have d3 := card_degree hA hK R P Q
  have j1 := card_joining (A := A) (P := P) hQR
  have j2 := card_joining (A := A) (P := Q) hRP
  have j3 := card_joining (A := A) (P := R) hPQ
  rw [through_rotate] at d2 j2
  rw [through_rotate, through_rotate] at d3 j3
  rcases (cl A P Q R).eq_empty_or_nonempty with hP0 | ⟨a₀, ha₀⟩
  · rw [hP0, Finset.card_empty] at *
    omega
  rcases (cl A Q R P).eq_empty_or_nonempty with hQ0 | ⟨b₀, hb₀⟩
  · rw [hQ0, Finset.card_empty] at *
    omega
  rcases (cl A R P Q).eq_empty_or_nonempty with hR0 | ⟨c₀, hc₀⟩
  · rw [hR0, Finset.card_empty] at *
    omega
  rw [mem_cl] at ha₀ hb₀ hc₀
  by_cases ht : ∃ a b c, Only A P Q R a ∧ Only A Q R P b ∧ Only A R P Q c ∧ Conc A a b c
  swap
  · have v1 := verts_ge S hQR hP ha₀
    have v2 := verts_ge S hRP hQ hb₀
    have v3 := verts_ge S hPQ hR hc₀
    have t1 := tn_eq_zero S (a := a₀) (P := P) (Q := Q) (R := R)
      fun b c hb hc h => ht ⟨a₀, b, c, ha₀, hb, hc, h⟩
    have t2 := tn_eq_zero S (a := b₀) (P := Q) (Q := R) (R := P)
      fun c a hc ha h => ht ⟨a, b₀, c, ha, hb₀, hc, h.rotate.rotate⟩
    have t3 := tn_eq_zero S (a := c₀) (P := R) (Q := P) (R := Q)
      fun a b ha hb h => ht ⟨a, b, c₀, ha, hb, hc₀, h.rotate⟩
    rw [t1, t1] at v1
    rw [t2, t2] at v2
    rw [t3, t3] at v3
    have k1 := hK a₀
    have k2 := hK b₀
    have k3 := hK c₀
    omega
  obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃⟩ := exists_ranks S hn hA ha₀ hb₀ hc₀
  obtain ⟨a, b, c, ha, hb, hc, habc⟩ := ht
  obtain ⟨s, hs⟩ := exists_sgn S ha
  obtain ⟨t, ht⟩ := exists_sgn S hb
  have hu := sg_eq_of_conc S hn hA (sgn_mul s t) ha hb hc habc hs ht
  have na : (cs S P Q R (sgn s)).Nonempty := ⟨a, mem_cs.2 ⟨ha, hs⟩⟩
  have nb : (cs S Q R P (sgn t)).Nonempty := ⟨b, mem_cs.2 ⟨hb, ht⟩⟩
  have nc : (cs S R P Q (sgn (xor s t))).Nonempty := ⟨c, mem_cs.2 ⟨hc, hu⟩⟩
  rcases (cs S P Q R (sgn (!s))).eq_empty_or_nonempty with ea | na'
  · have e : s = xor t (xor s t) := by cases s <;> cases t <;> rfl
    rw [e] at ea
    have := one_sided S hn hA hK hPQ hRP hQ hR hr₂ ea nb nc
    omega
  rcases (cs S Q R P (sgn (!t))).eq_empty_or_nonempty with eb | nb'
  · have e : t = xor (xor s t) s := by cases s <;> cases t <;> rfl
    rw [e] at eb
    have := one_sided S hn hA hK hQR hPQ hR hP hr₃ eb nc na
    omega
  rcases (cs S R P Q (sgn (!xor s t))).eq_empty_or_nonempty with ec | nc'
  · have := one_sided S hn hA hK hRP hQR hP hQ hr₁ ec na nb
    omega
  have two : ∀ {p : Bool → Prop} (x : Bool), p x → p (!x) → ∀ y, p y := by
    intro p x h1 h2 y
    cases x <;> cases y <;> assumption
  have na := two (p := fun s => (cs S P Q R (sgn s)).Nonempty) s na na'
  have nb := two (p := fun s => (cs S Q R P (sgn s)).Nonempty) t nb nb'
  have nc := two (p := fun s => (cs S R P Q (sgn s)).Nonempty) _ nc nc'
  rw [through_eq_empty S hn hPQ hRP na, Finset.card_empty, add_zero]
  choose x hx using fun s => exists_marks (na s) r₁
  choose y hy using fun s => exists_marks (nb s) r₂
  choose z hz using fun s => exists_marks (nc s) r₃
  have e1 := card_cl S P Q R
  have e2 := card_cl S Q R P
  have e3 := card_cl S R P Q
  have k := count_arith K (both A P Q R).card (both A Q R P).card (both A R P Q).card
    (fun s => (cs S P Q R (sgn s)).card) (fun s => (cs S Q R P (sgn s)).card)
    (fun s => (cs S R P Q (sgn s)).card)
    (fun s l t => tn S P Q R (x s l) (sgn t)) (fun s l t => tn S Q R P (y s l) (sgn t))
    (fun s l t => tn S R P Q (z s l) (sgn t))
    (fun s t l => pair_marks S hn hA hr₁ (hx s) (hy t) l)
    (fun s t l => pair_marks S hn hA hr₂ (hy s) (hz t) l)
    (fun s t l => pair_marks S hn hA hr₃ (hz s) (hx t) l)
    (fun s l => by
      have h1 := verts_ge S hQR hP (mem_cs.1 (hx s l).1).1
      have h2 := hK (x s l)
      simp only [sgn, Bool.cond_true, Bool.cond_false]
      omega)
    (fun s l => by
      have h1 := verts_ge S hRP hQ (mem_cs.1 (hy s l).1).1
      have h2 := hK (y s l)
      simp only [sgn, Bool.cond_true, Bool.cond_false]
      omega)
    (fun s l => by
      have h1 := verts_ge S hPQ hR (mem_cs.1 (hz s l).1).1
      have h2 := hK (z s l)
      simp only [sgn, Bool.cond_true, Bool.cond_false]
      omega)
    (by omega) (by omega) (by omega)
  simp only [sgn, Bool.cond_true, Bool.cond_false] at k
  rw [e1, e2, e3]
  exact k

/-- With at most two vertices on every member, an arrangement that is not a pencil has at most three
members. -/
theorem le_three (hA : ¬ A.IsPencil) (hK : ∀ i, A.vertsOn i ≤ 2) : n ≤ 3 := by
  classical
  by_contra hn
  let i : Fin n := ⟨0, by omega⟩
  have h := card_le_vertsOn (A := A) (a := i) (L := Finset.univ.erase i) (by simp) ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h
    have := hK i
    omega
  · rintro l hl l' hl' hll ⟨q, h1, h2, h3⟩
    obtain ⟨d, hd⟩ := exists_card_le (L := {i, l, l'}) hA q (by simp [h1, h2, h3])
    rw [Finset.card_eq_three.2 ⟨i, l, l', (Finset.ne_of_mem_erase hl).symm,
      (Finset.ne_of_mem_erase hl').symm, hll, rfl⟩] at hd
    have := hK d
    omega

/-- The upper bound in the form used by the main theorem. -/
theorem upper_bound {K : ℕ} (hn : 3 ≤ n) (hA : ¬ A.IsPencil) (hK : ∀ i, A.vertsOn i ≤ K)
    {S : Finset RP2} (hS : (S : Set RP2) ⊆ A.vertexSet) (hS3 : S.card = 3) :
    (A.linesMeeting S).ncard ≤ if K = 2 then 3 else if Even K then 2 * K + 1 else 2 * K := by
  classical
  split_ifs with h2 he
  · subst h2
    refine le_trans ?_ (le_three hA hK)
    have := Set.ncard_le_card (A.linesMeeting S)
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  all_goals
    obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 hS3
    obtain ⟨P, rfl⟩ := toRP2_surjective p
    obtain ⟨Q, rfl⟩ := toRP2_surjective q
    obtain ⟨R, rfl⟩ := toRP2_surjective r
    have h := card_meeting_le (by omega) hA hK hpq hqr hpr.symm (hS (by simp)) (hS (by simp))
      (hS (by simp)) (T := {toRP2 P, toRP2 Q, toRP2 R}) (by simp)
  · exact h.1
  · exact h.2 (Nat.not_even_iff.1 he)

end ThreeVertexLineCoverPseudolineArrangements
