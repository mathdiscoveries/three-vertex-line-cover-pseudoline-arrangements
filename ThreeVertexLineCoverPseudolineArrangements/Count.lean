/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ThreeVertexLineCoverPseudolineArrangements.Signs
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Counting vertices on the members of an arrangement

Members met by `a` at different points give different vertices on `a` (`card_le_vertsOn`). This
gives lower bounds for the number of vertices on a member through one centre (`verts_ge`), and
`pair_le` bounds the sum of the numbers of triple points of one sign pattern, with product `-1`, on
two members at matching ends of two sign classes.
-/

public section

open Set

namespace ThreeVertexLineCoverPseudolineArrangements

namespace PseudolineArrangement

variable {n : ℕ} (A : PseudolineArrangement n)

/-- An arrangement has finitely many vertices. -/
theorem finite_vertexSet : A.vertexSet.Finite := by
  have h : A.vertexSet ⊆ ⋃ i : Fin n, ⋃ j : Fin n, {p | i ≠ j ∧ p ∈ A.curve i ∧ p ∈ A.curve j} := by
    rintro p ⟨i, j, h⟩
    exact mem_iUnion₂.2 ⟨i, j, h⟩
  refine (finite_iUnion fun i => finite_iUnion fun j => ?_).subset h
  exact Set.Subsingleton.finite fun p hp q hq =>
    eq_of_mem hp.1 hp.2.1 hp.2.2 hq.2.1 hq.2.2

end PseudolineArrangement

variable {n : ℕ} {A : PseudolineArrangement n}

/-- Members that meet `a` at different points give different vertices on `a`. -/
theorem card_le_vertsOn {a : Fin n} {L : Finset (Fin n)} (ha : a ∉ L)
    (hL : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → ¬ Conc A a l l') : L.card ≤ A.vertsOn a := by
  have h : ∀ l, ∃ p, a ≠ l → p ∈ A.curve a ∧ p ∈ A.curve l := by
    intro l
    by_cases hl : a = l
    · obtain ⟨γ, -, -, hγ⟩ := (A.isPseudoline a).1
      exact ⟨γ 1, fun h => absurd hl h⟩
    · obtain ⟨p, hp⟩ := PseudolineArrangement.exists_common (A := A) hl
      exact ⟨p, fun _ => hp⟩
  choose f hf using h
  have ne : ∀ l ∈ L, a ≠ l := by
    rintro l hl rfl
    exact ha hl
  rw [PseudolineArrangement.vertsOn, ← Set.ncard_coe_finset L]
  refine Set.ncard_le_ncard_of_injOn f (fun l hl => ?_) (fun l hl l' hl' h => ?_)
    (A.finite_vertexSet.subset inter_subset_left)
  · obtain ⟨h1, h2⟩ := hf l (ne l hl)
    exact ⟨⟨a, l, ne l hl, h1, h2⟩, h1⟩
  · by_contra hll
    obtain ⟨h1, h2⟩ := hf l (ne l hl)
    exact hL l hl l' hl' hll ⟨f l, h1, h2, h ▸ (hf l' (ne l' hl')).2⟩

/-- If the members of `L` avoid the vertex `p` on `a` and meet `a` at pairwise different points,
then `a` has at least `L.card + 1` vertices. -/
theorem card_add_one_le_vertsOn {a : Fin n} {p : RP2} (hp : p ∈ A.vertexSet) (hpa : p ∈ A.curve a)
    {L : Finset (Fin n)} (hpL : ∀ l ∈ L, p ∉ A.curve l)
    (hL : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → ¬ Conc A a l l') : L.card + 1 ≤ A.vertsOn a := by
  classical
  obtain ⟨k, hka, hk⟩ : ∃ k, k ≠ a ∧ p ∈ A.curve k := by
    obtain ⟨i, j, hij, hi, hj⟩ := hp
    by_cases h : i = a
    · exact ⟨j, fun h' => hij (h.trans h'.symm), hj⟩
    · exact ⟨i, h, hi⟩
  have hkL : k ∉ L := fun h => hpL k h hk
  have key : ∀ l ∈ L, ¬ Conc A a k l := by
    rintro l hl ⟨q, h1, h2, h3⟩
    exact hpL l hl (PseudolineArrangement.eq_of_mem hka.symm h1 h2 hpa hk ▸ h3)
  rw [← Finset.card_insert_of_notMem hkL]
  refine card_le_vertsOn ?_ ?_
  · rw [Finset.mem_insert]
    rintro (h | h)
    · exact hka h.symm
    · exact hpL a h hpa
  · intro l hl l' hl' hll
    rw [Finset.mem_insert] at hl hl'
    rcases hl with rfl | hl <;> rcases hl' with rfl | hl'
    · exact absurd rfl hll
    · exact key l' hl'
    · exact fun ⟨q, h1, h2, h3⟩ => key l hl ⟨q, h1, h3, h2⟩
    · exact hL l hl l' hl' hll

/-- In an arrangement whose members do not all pass through one point, every member contains at
least two vertices. -/
theorem two_le_vertsOn_aux (hA : ¬ A.IsPencil) (i : Fin n) : 2 ≤ A.vertsOn i := by
  classical
  obtain ⟨γ, -, -, hγ⟩ := (A.isPseudoline i).1
  obtain ⟨j, hj⟩ := exists_avoiding hA (γ 1)
  have hij : i ≠ j := by
    rintro rfl
    exact hj (hγ ▸ ⟨1, rfl⟩)
  obtain ⟨p, hp, hp'⟩ := PseudolineArrangement.exists_common (A := A) hij
  obtain ⟨k, hk⟩ := exists_avoiding hA p
  have := card_add_one_le_vertsOn (a := i) (p := p) (L := {k}) ⟨i, j, hij, hp, hp'⟩ hp
    (by simpa using hk) (by simp)
  simpa using this

/-- If the members of `L` pass through `p` and the arrangement is not a pencil, some member has at
least `L.card` vertices. The proof takes a member that avoids `p`. -/
theorem exists_card_le (hA : ¬ A.IsPencil) (p : RP2) {L : Finset (Fin n)}
    (hL : ∀ l ∈ L, p ∈ A.curve l) : ∃ i, L.card ≤ A.vertsOn i := by
  obtain ⟨d, hd⟩ := exists_avoiding hA p
  refine ⟨d, card_le_vertsOn (fun h => hd (hL d h)) ?_⟩
  rintro l hl l' hl' hll ⟨q, h1, h2, h3⟩
  exact hd (PseudolineArrangement.eq_of_mem hll h2 h3 (hL l hl) (hL l' hl') ▸ h1)

/-! ## The classes -/

open Classical in
/-- The members through `P` that avoid `Q` and `R`. -/
@[expose] noncomputable def cl (A : PseudolineArrangement n) (P Q R : S2) : Finset (Fin n) :=
  Finset.univ.filter fun a => Only A P Q R a

open Classical in
/-- The members through `Q` and `R` that avoid `P`. -/
@[expose] noncomputable def both (A : PseudolineArrangement n) (P Q R : S2) : Finset (Fin n) :=
  Finset.univ.filter fun a => toRP2 Q ∈ A.curve a ∧ toRP2 R ∈ A.curve a ∧ toRP2 P ∉ A.curve a

open Classical in
/-- The members of the class of `P` with sign `s`. -/
@[expose] noncomputable def cs (S : Sides A) (P Q R : S2) (s : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun a => Only A P Q R a ∧ S.sg Q R a = s

open Classical in
/-- The number of members of the class of `Q` with sign `s` that meet `a` in a point of a member of
the class of `R`. -/
@[expose] noncomputable def tn (S : Sides A) (P Q R : S2) (a : Fin n) (s : ℝ) : ℕ :=
  ((cs S Q R P s).filter fun b => ∃ c, Only A R P Q c ∧ Conc A a b c).card

theorem mem_cl {P Q R : S2} {a : Fin n} : a ∈ cl A P Q R ↔ Only A P Q R a := by simp [cl]

theorem mem_both {P Q R : S2} {a : Fin n} : a ∈ both A P Q R ↔
    toRP2 Q ∈ A.curve a ∧ toRP2 R ∈ A.curve a ∧ toRP2 P ∉ A.curve a := by simp [both]

theorem mem_cs {S : Sides A} {P Q R : S2} {s : ℝ} {a : Fin n} :
    a ∈ cs S P Q R s ↔ Only A P Q R a ∧ S.sg Q R a = s := by simp [cs]

theorem sg_eq_or (S : Sides A) {P Q R : S2} {a : Fin n} (ha : Only A P Q R a) :
    S.sg Q R a = 1 ∨ S.sg Q R a = -1 := mul_self_eq_one_iff.1 (S.sg_sq ha)

theorem card_cl (S : Sides A) (P Q R : S2) :
    (cl A P Q R).card = (cs S P Q R 1).card + (cs S P Q R (-1)).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    rw [Finset.mem_union, mem_cl, mem_cs, mem_cs]
    constructor
    · intro h
      rcases sg_eq_or S h with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (h | h) <;> exact h.1
  · rw [Finset.disjoint_left]
    intro a h1 h2
    have := (mem_cs.1 h1).2.symm.trans (mem_cs.1 h2).2
    norm_num at this

/-- Vertices on a member through one centre alone. -/
theorem verts_ge (S : Sides A) {P Q R : S2} (hQR : toRP2 Q ≠ toRP2 R)
    (hP : toRP2 P ∈ A.vertexSet) {a : Fin n} (ha : Only A P Q R a) :
    1 + (both A P Q R).card + (cl A Q R P).card + (cl A R P Q).card ≤
      A.vertsOn a + tn S P Q R a 1 + tn S P Q R a (-1) := by
  classical
  let B' := (cl A Q R P).filter fun b => ¬ ∃ c, Only A R P Q c ∧ Conc A a b c
  have h1 : (cl A Q R P).card = tn S P Q R a 1 + tn S P Q R a (-1) + B'.card := by
    rw [← Finset.card_filter_add_card_filter_not
      (s := cl A Q R P) (fun b => ∃ c, Only A R P Q c ∧ Conc A a b c)]
    refine congrArg (· + B'.card) ?_
    rw [tn, tn, ← Finset.card_union_of_disjoint]
    · refine congrArg Finset.card ?_
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, mem_cl, mem_cs]
      constructor
      · rintro ⟨h, h'⟩
        rcases sg_eq_or S h with e | e
        · exact Or.inl ⟨⟨h, e⟩, h'⟩
        · exact Or.inr ⟨⟨h, e⟩, h'⟩
      · rintro (h | h) <;> exact ⟨h.1.1, h.2⟩
    · rw [Finset.disjoint_left]
      intro b h1 h2
      have := (mem_cs.1 (Finset.mem_filter.1 h1).1).2.symm.trans
        (mem_cs.1 (Finset.mem_filter.1 h2).1).2
      norm_num at this
  have d1 : Disjoint (both A P Q R) (cl A R P Q ∪ B') := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    rw [mem_both] at h1
    rcases Finset.mem_union.1 h2 with h | h
    · exact (mem_cl.1 h).off' h1.1
    · exact (mem_cl.1 (Finset.mem_filter.1 h).1).off h1.2.1
  have d2 : Disjoint (cl A R P Q) B' := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    exact (mem_cl.1 h1).off' (mem_cl.1 (Finset.mem_filter.1 h2).1).on
  have nc : ∀ {z : S2} {l l' : Fin n}, toRP2 z ∉ A.curve a → toRP2 z ∈ A.curve l →
      toRP2 z ∈ A.curve l' → l ≠ l' → ¬ Conc A a l l' := by
    rintro z l l' hz hl hl' hll ⟨q, h1, h2, h3⟩
    exact hz (PseudolineArrangement.eq_of_mem hll h2 h3 hl hl' ▸ h1)
  have h2 := card_add_one_le_vertsOn (a := a) (L := both A P Q R ∪ (cl A R P Q ∪ B')) hP ha.on
    (fun l hl => by
      rcases Finset.mem_union.1 hl with h | h
      · exact (mem_both.1 h).2.2
      rcases Finset.mem_union.1 h with h | h
      · exact (mem_cl.1 h).off
      · exact (mem_cl.1 (Finset.mem_filter.1 h).1).off')
    (fun l hl l' hl' hll => by
      rcases Finset.mem_union.1 hl with h | h
      · have k := mem_both.1 h
        rcases Finset.mem_union.1 hl' with h' | h'
        · have k' := mem_both.1 h'
          exact absurd (PseudolineArrangement.eq_of_mem hll k.1 k'.1 k.2.1 k'.2.1) hQR
        rcases Finset.mem_union.1 h' with h' | h'
        · exact nc ha.off' k.2.1 (mem_cl.1 h').on hll
        · exact nc ha.off k.1 (mem_cl.1 (Finset.mem_filter.1 h').1).on hll
      rcases Finset.mem_union.1 h with h | h
      · have k := mem_cl.1 h
        rcases Finset.mem_union.1 hl' with h' | h'
        · exact nc ha.off' k.on (mem_both.1 h').2.1 hll
        rcases Finset.mem_union.1 h' with h' | h'
        · exact nc ha.off' k.on (mem_cl.1 h').on hll
        · rintro ⟨q, h1, h2, h3⟩
          exact (Finset.mem_filter.1 h').2 ⟨l, k, q, h1, h3, h2⟩
      · have k := mem_cl.1 (Finset.mem_filter.1 h).1
        rcases Finset.mem_union.1 hl' with h' | h'
        · exact nc ha.off k.on (mem_both.1 h').1 hll
        rcases Finset.mem_union.1 h' with h' | h'
        · intro hc
          exact (Finset.mem_filter.1 h).2 ⟨l', mem_cl.1 h', hc⟩
        · exact nc ha.off k.on (mem_cl.1 (Finset.mem_filter.1 h').1).on hll)
  rw [Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2] at h2
  omega

/-! ## Rankings -/

/-- The property of the rankings `r` of the class of `P` and `r'` of the class of `Q` that is used
in the count: see `Centred.concurrent_of_rank`. -/
@[expose] def RankProp (S : Sides A) (P Q R : S2) (r r' : Fin n → ℝ) : Prop :=
  ∀ a a' b b' c, Only A P Q R a → Only A P Q R a' → Only A Q R P b → Only A Q R P b' →
    Only A R P Q c → S.sg Q R a = S.sg Q R a' → Conc A a b' c → Conc A a' b c →
    0 ≤ (r a' - r a) * (S.sg P Q c * (r' b' - r' b)) → Conc A a b c

theorem exists_ranks (S : Sides A) (hn : 2 ≤ n) (hA : ¬ A.IsPencil) {P Q R : S2} {a₀ b₀ c₀ : Fin n}
    (ha₀ : Only A P Q R a₀) (hb₀ : Only A Q R P b₀) (hc₀ : Only A R P Q c₀) :
    ∃ r₁ r₂ r₃ : Fin n → ℝ, RankProp S P Q R r₁ r₂ ∧ RankProp S Q R P r₂ r₃ ∧
      RankProp S R P Q r₃ r₁ := by
  have base : ∀ l, ∃ y : S2, toRP2 y ∈ A.curve l ∧ (Only A P Q R l → y = P) ∧
      (Only A Q R P l → y = Q) ∧ (Only A R P Q l → y = R) := by
    intro l
    by_cases h1 : Only A P Q R l
    · exact ⟨P, h1.on, fun _ => rfl, fun h => absurd h.on h1.off, fun h => absurd h.on h1.off'⟩
    by_cases h2 : Only A Q R P l
    · exact ⟨Q, h2.on, fun h => absurd h h1, fun _ => rfl, fun h => absurd h.on h2.off⟩
    by_cases h3 : Only A R P Q l
    · exact ⟨R, h3.on, fun h => absurd h h1, fun h => absurd h h2, fun _ => rfl⟩
    · obtain ⟨p, hp⟩ := (A.infinite_curve hn l).nonempty
      obtain ⟨y, rfl⟩ := toRP2_surjective p
      exact ⟨y, hp, fun h => absurd h h1, fun h => absurd h h2, fun h => absurd h h3⟩
  choose X hX x1 x2 x3 using base
  obtain ⟨F⟩ := exists_frame S hn X hX
  have C : Centred F P Q R := ⟨hn, hA, x1, x2, x3⟩
  obtain ⟨u, v, w, huv, hvw, hwu⟩ := C.exists_split hb₀ hc₀
  exact ⟨_, _, _,
    fun a a' b b' c ha ha' hb hb' hc => C.concurrent_of_rank hb₀ hc₀ huv hvw hwu ha ha' hb hb' hc,
    fun a a' b b' c ha ha' hb hb' hc =>
      C.rotate.concurrent_of_rank hc₀ ha₀ hvw hwu huv ha ha' hb hb' hc,
    fun a a' b b' c ha ha' hb hb' hc =>
      C.rotate.rotate.concurrent_of_rank ha₀ hb₀ hwu huv hvw ha ha' hb hb' hc⟩

/-- For three concurrent members the signs determine each other. -/
theorem sg_eq_of_conc (S : Sides A) (hn : 2 ≤ n) (hA : ¬ A.IsPencil) {P Q R : S2} {s t u : ℝ}
    (hstu : s * t * u = -1) {a b c : Fin n} (ha : Only A P Q R a) (hb : Only A Q R P b)
    (hc : Only A R P Q c) (h : Conc A a b c) (ha' : S.sg Q R a = s) (hb' : S.sg R P b = t) :
    S.sg P Q c = u := by
  have h1 := sign_mul_of_concurrent S hn hA ha hb hc h
  rw [ha', hb'] at h1
  have h0 : s * t ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    norm_num at h1
  exact mul_left_cancel₀ h0 (h1.trans hstu.symm)

/-- For a sign pattern with product `-1`, take `a` and `b` at matching ends of their sign classes
as specified by `hab`. At most one member of the third sign class passes through triple points on
both, so the numbers of these triple points on `a` and on `b` add up to at most the size of that
class plus one. -/
theorem pair_le (S : Sides A) (hn : 2 ≤ n) (hA : ¬ A.IsPencil) {P Q R : S2} {r r' : Fin n → ℝ}
    (hr : RankProp S P Q R r r') {s t u : ℝ} (hstu : s * t * u = -1) {a b : Fin n}
    (ha : a ∈ cs S P Q R s) (hb : b ∈ cs S Q R P t)
    (hab : ∀ a' ∈ cs S P Q R s, ∀ b' ∈ cs S Q R P t, 0 ≤ (r a' - r a) * (u * (r' b' - r' b))) :
    tn S P Q R a t + tn S Q R P b u ≤ (cs S R P Q u).card + 1 := by
  classical
  obtain ⟨ha, has⟩ := mem_cs.1 ha
  obtain ⟨hb, hbt⟩ := mem_cs.1 hb
  let U := (cs S R P Q u).filter fun c => ∃ b, Only A Q R P b ∧ Conc A a b c
  let V := (cs S R P Q u).filter fun c => ∃ a, Only A P Q R a ∧ Conc A b c a
  have h1 : tn S P Q R a t ≤ U.card := by
    have ex : ∀ b', ∃ c, (∃ c, Only A R P Q c ∧ Conc A a b' c) → Only A R P Q c ∧ Conc A a b' c := by
      intro b'
      by_cases h : ∃ c, Only A R P Q c ∧ Conc A a b' c
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨b', fun h' => absurd h' h⟩
    choose f hf using ex
    refine Finset.card_le_card_of_injOn f (fun b' hb' => ?_) fun b₁ h₁ b₂ h₂ h => ?_
    · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb')
      obtain ⟨hb1, hb3⟩ := mem_cs.1 hb1
      obtain ⟨hc, hc'⟩ := hf b' hb2
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_cs.2
        ⟨hc, sg_eq_of_conc S hn hA hstu ha hb1 hc hc' has hb3⟩, b', hb1, hc'⟩)
    · obtain ⟨k1, k2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h₁)
      obtain ⟨l1, l2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h₂)
      obtain ⟨hc, q, q1, q2, q3⟩ := hf b₁ k2
      obtain ⟨-, q', q1', q2', q3'⟩ := hf b₂ l2
      rw [← h] at q3'
      have e := PseudolineArrangement.eq_of_mem (hc.ne ha).symm q1 q3 q1' q3'
      rw [← e] at q2'
      by_contra hne
      have e' := PseudolineArrangement.eq_of_mem hne q2 q2' (mem_cs.1 k1).1.on (mem_cs.1 l1).1.on
      exact ha.off (e' ▸ q1)
  have h2 : tn S Q R P b u = V.card := rfl
  have h3 : (U ∪ V).card ≤ (cs S R P Q u).card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have h4 : (U ∩ V).card ≤ 1 := by
    have key : ∀ c ∈ U ∩ V, Only A R P Q c ∧ Conc A a b c := by
      intro c hc
      obtain ⟨hU, hV⟩ := Finset.mem_inter.1 hc
      obtain ⟨hc1, b', hb', k1⟩ := Finset.mem_filter.1 hU
      obtain ⟨-, a', ha', k2⟩ := Finset.mem_filter.1 hV
      obtain ⟨hc1, hc2⟩ := mem_cs.1 hc1
      have k2' : Conc A a' b c := k2.rotate.rotate
      have sb' : S.sg R P b' = t := sg_eq_of_conc S hn hA (P := R) (Q := P) (R := Q)
        (by linear_combination hstu) hc1 ha hb' k1.rotate.rotate hc2 has
      have sa' : S.sg Q R a' = s := sg_eq_of_conc S hn hA (P := Q) (Q := R) (R := P)
        (by linear_combination hstu) hb hc1 ha' k2 hbt hc2
      refine ⟨hc1, hr a a' b b' c ha ha' hb hb' hc1 (has.trans sa'.symm) k1 k2' ?_⟩
      rw [hc2]
      exact hab a' (mem_cs.2 ⟨ha', sa'⟩) b' (mem_cs.2 ⟨hb', sb'⟩)
    rw [Finset.card_le_one]
    intro c hc c' hc'
    obtain ⟨k1, q, q1, q2, q3⟩ := key c hc
    obtain ⟨l1, q', q1', q2', q3'⟩ := key c' hc'
    by_contra hne
    rw [← PseudolineArrangement.eq_of_mem (ha.ne hb) q1 q2 q1' q2'] at q3'
    exact ha.off' (PseudolineArrangement.eq_of_mem hne q3 q3' k1.on l1.on ▸ q1)
  have h5 := Finset.card_union_add_card_inter U V
  omega

end ThreeVertexLineCoverPseudolineArrangements
