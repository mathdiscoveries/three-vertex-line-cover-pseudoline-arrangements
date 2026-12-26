/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Notation
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith

/-!
# The arithmetic of the count

`p`, `q`, `r` are the sizes of the sign classes of the three families, `a s l t` is the number of
triple points of type `t` on the extreme member `l` of the class with sign `s`, and `e₁`, `e₂`, `e₃`
say whether two of the three centres are joined by a member.
-/

public section

namespace ThreeVertexLineCoverPseudolineArrangements

/-- Adding the pair inequalities `hAB`, `hBC`, `hCA` once and the vertex inequalities `hA`, `hB`,
`hC` twice, and dividing by four, gives this bound. -/
theorem count_sum {K e₁ e₂ e₃ : ℕ} {p q r : Bool → ℕ} {a b c : Bool → Bool → Bool → ℕ}
    (hAB : ∀ s t l, a s l t + b t (l == xor s t) (xor s t) ≤ r (xor s t) + 1)
    (hBC : ∀ s t l, b s l t + c t (l == xor s t) (xor s t) ≤ p (xor s t) + 1)
    (hCA : ∀ s t l, c s l t + a t (l == xor s t) (xor s t) ≤ q (xor s t) + 1)
    (hA : ∀ s l, 1 + e₁ + (q true + q false) + (r true + r false) ≤
      K + a s l true + a s l false)
    (hB : ∀ s l, 1 + e₂ + (r true + r false) + (p true + p false) ≤
      K + b s l true + b s l false)
    (hC : ∀ s l, 1 + e₃ + (p true + p false) + (q true + q false) ≤
      K + c s l true + c s l false) :
    3 * (p true + p false + (q true + q false) + (r true + r false)) + 2 * (e₁ + e₂ + e₃) ≤ 6 * K := by
  have h1 : a true true true + b true false false ≤
      r false + 1 := hAB true true true
  have h2 : a true false true + b true true false ≤
      r false + 1 := hAB true true false
  have h3 : a true true false + b false true true ≤
      r true + 1 := hAB true false true
  have h4 : a true false false + b false false true ≤
      r true + 1 := hAB true false false
  have h5 : a false true true + b true true true ≤
      r true + 1 := hAB false true true
  have h6 : a false false true + b true false true ≤
      r true + 1 := hAB false true false
  have h7 : a false true false + b false false false ≤
      r false + 1 := hAB false false true
  have h8 : a false false false + b false true false ≤
      r false + 1 := hAB false false false
  have h9 : b true true true + c true false false ≤
      p false + 1 := hBC true true true
  have h10 : b true false true + c true true false ≤
      p false + 1 := hBC true true false
  have h11 : b true true false + c false true true ≤
      p true + 1 := hBC true false true
  have h12 : b true false false + c false false true ≤
      p true + 1 := hBC true false false
  have h13 : b false true true + c true true true ≤
      p true + 1 := hBC false true true
  have h14 : b false false true + c true false true ≤
      p true + 1 := hBC false true false
  have h15 : b false true false + c false false false ≤
      p false + 1 := hBC false false true
  have h16 : b false false false + c false true false ≤
      p false + 1 := hBC false false false
  have h17 : c true true true + a true false false ≤
      q false + 1 := hCA true true true
  have h18 : c true false true + a true true false ≤
      q false + 1 := hCA true true false
  have h19 : c true true false + a false true true ≤
      q true + 1 := hCA true false true
  have h20 : c true false false + a false false true ≤
      q true + 1 := hCA true false false
  have h21 : c false true true + a true true true ≤
      q true + 1 := hCA false true true
  have h22 : c false false true + a true false true ≤
      q true + 1 := hCA false true false
  have h23 : c false true false + a false false false ≤
      q false + 1 := hCA false false true
  have h24 : c false false false + a false true false ≤
      q false + 1 := hCA false false false
  have h25 : 1 + e₁ + (q true + q false) + (r true + r false) ≤
      K + a true true true + a true true false := hA true true
  have h26 : 1 + e₁ + (q true + q false) + (r true + r false) ≤
      K + a true false true + a true false false := hA true false
  have h27 : 1 + e₁ + (q true + q false) + (r true + r false) ≤
      K + a false true true + a false true false := hA false true
  have h28 : 1 + e₁ + (q true + q false) + (r true + r false) ≤
      K + a false false true + a false false false := hA false false
  have h29 : 1 + e₂ + (r true + r false) + (p true + p false) ≤
      K + b true true true + b true true false := hB true true
  have h30 : 1 + e₂ + (r true + r false) + (p true + p false) ≤
      K + b true false true + b true false false := hB true false
  have h31 : 1 + e₂ + (r true + r false) + (p true + p false) ≤
      K + b false true true + b false true false := hB false true
  have h32 : 1 + e₂ + (r true + r false) + (p true + p false) ≤
      K + b false false true + b false false false := hB false false
  have h33 : 1 + e₃ + (p true + p false) + (q true + q false) ≤
      K + c true true true + c true true false := hC true true
  have h34 : 1 + e₃ + (p true + p false) + (q true + q false) ≤
      K + c true false true + c true false false := hC true false
  have h35 : 1 + e₃ + (p true + p false) + (q true + q false) ≤
      K + c false true true + c false true false := hC false true
  have h36 : 1 + e₃ + (p true + p false) + (q true + q false) ≤
      K + c false false true + c false false false := hC false false
  linarith

/-- If the three joins of the centres are members and the bound of `count_sum` is an equality,
`K` is even: the parities of the nine equations `f3`, …, `f33` add up to the parity of `K`. -/
theorem count_even {K : ℕ} {p q r : Bool → ℕ} {a b c : Bool → Bool → Bool → ℕ}
    (hAB : ∀ s t l, a s l t + b t (l == xor s t) (xor s t) ≤ r (xor s t) + 1)
    (hBC : ∀ s t l, b s l t + c t (l == xor s t) (xor s t) ≤ p (xor s t) + 1)
    (hCA : ∀ s t l, c s l t + a t (l == xor s t) (xor s t) ≤ q (xor s t) + 1)
    (hA : ∀ s l, 1 + 1 + (q true + q false) + (r true + r false) ≤
      K + a s l true + a s l false)
    (hB : ∀ s l, 1 + 1 + (r true + r false) + (p true + p false) ≤
      K + b s l true + b s l false)
    (hC : ∀ s l, 1 + 1 + (p true + p false) + (q true + q false) ≤
      K + c s l true + c s l false)
    (hN : p true + p false + (q true + q false) + (r true + r false) + 2 = 2 * K) :
    K % 2 = 0 := by
  have h1 : a true true true + b true false false ≤
      r false + 1 := hAB true true true
  have h2 : a true false true + b true true false ≤
      r false + 1 := hAB true true false
  have h3 : a true true false + b false true true ≤
      r true + 1 := hAB true false true
  have h4 : a true false false + b false false true ≤
      r true + 1 := hAB true false false
  have h5 : a false true true + b true true true ≤
      r true + 1 := hAB false true true
  have h6 : a false false true + b true false true ≤
      r true + 1 := hAB false true false
  have h7 : a false true false + b false false false ≤
      r false + 1 := hAB false false true
  have h8 : a false false false + b false true false ≤
      r false + 1 := hAB false false false
  have h9 : b true true true + c true false false ≤
      p false + 1 := hBC true true true
  have h10 : b true false true + c true true false ≤
      p false + 1 := hBC true true false
  have h11 : b true true false + c false true true ≤
      p true + 1 := hBC true false true
  have h12 : b true false false + c false false true ≤
      p true + 1 := hBC true false false
  have h13 : b false true true + c true true true ≤
      p true + 1 := hBC false true true
  have h14 : b false false true + c true false true ≤
      p true + 1 := hBC false true false
  have h15 : b false true false + c false false false ≤
      p false + 1 := hBC false false true
  have h16 : b false false false + c false true false ≤
      p false + 1 := hBC false false false
  have h17 : c true true true + a true false false ≤
      q false + 1 := hCA true true true
  have h18 : c true false true + a true true false ≤
      q false + 1 := hCA true true false
  have h19 : c true true false + a false true true ≤
      q true + 1 := hCA true false true
  have h20 : c true false false + a false false true ≤
      q true + 1 := hCA true false false
  have h21 : c false true true + a true true true ≤
      q true + 1 := hCA false true true
  have h22 : c false false true + a true false true ≤
      q true + 1 := hCA false true false
  have h23 : c false true false + a false false false ≤
      q false + 1 := hCA false false true
  have h24 : c false false false + a false true false ≤
      q false + 1 := hCA false false false
  have h25 : 1 + 1 + (q true + q false) + (r true + r false) ≤
      K + a true true true + a true true false := hA true true
  have h26 : 1 + 1 + (q true + q false) + (r true + r false) ≤
      K + a true false true + a true false false := hA true false
  have h27 : 1 + 1 + (q true + q false) + (r true + r false) ≤
      K + a false true true + a false true false := hA false true
  have h28 : 1 + 1 + (q true + q false) + (r true + r false) ≤
      K + a false false true + a false false false := hA false false
  have h29 : 1 + 1 + (r true + r false) + (p true + p false) ≤
      K + b true true true + b true true false := hB true true
  have h30 : 1 + 1 + (r true + r false) + (p true + p false) ≤
      K + b true false true + b true false false := hB true false
  have h31 : 1 + 1 + (r true + r false) + (p true + p false) ≤
      K + b false true true + b false true false := hB false true
  have h32 : 1 + 1 + (r true + r false) + (p true + p false) ≤
      K + b false false true + b false false false := hB false false
  have h33 : 1 + 1 + (p true + p false) + (q true + q false) ≤
      K + c true true true + c true true false := hC true true
  have h34 : 1 + 1 + (p true + p false) + (q true + q false) ≤
      K + c true false true + c true false false := hC true false
  have h35 : 1 + 1 + (p true + p false) + (q true + q false) ≤
      K + c false true true + c false true false := hC false true
  have h36 : 1 + 1 + (p true + p false) + (q true + q false) ≤
      K + c false false true + c false false false := hC false false
  obtain ⟨d3, f3⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨d5, f5⟩ := Nat.exists_eq_add_of_le h5
  obtain ⟨d11, f11⟩ := Nat.exists_eq_add_of_le h11
  obtain ⟨d13, f13⟩ := Nat.exists_eq_add_of_le h13
  obtain ⟨d19, f19⟩ := Nat.exists_eq_add_of_le h19
  obtain ⟨d21, f21⟩ := Nat.exists_eq_add_of_le h21
  obtain ⟨d25, f25⟩ := Nat.exists_eq_add_of_le h25
  obtain ⟨d29, f29⟩ := Nat.exists_eq_add_of_le h29
  obtain ⟨d33, f33⟩ := Nat.exists_eq_add_of_le h33
  have z : d3 + d5 + d11 + d13 + d19 + d21 + 2 * (d25 + d29 + d33) ≤ 0 := by
    linarith
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 hAB hBC hCA hA hB hC
  omega

theorem count_arith (K e₁ e₂ e₃ : ℕ) (p q r : Bool → ℕ) (a b c : Bool → Bool → Bool → ℕ)
    (hAB : ∀ s t l, a s l t + b t (l == xor s t) (xor s t) ≤ r (xor s t) + 1)
    (hBC : ∀ s t l, b s l t + c t (l == xor s t) (xor s t) ≤ p (xor s t) + 1)
    (hCA : ∀ s t l, c s l t + a t (l == xor s t) (xor s t) ≤ q (xor s t) + 1)
    (hA : ∀ s l, 1 + e₁ + (q true + q false) + (r true + r false) ≤
      K + a s l true + a s l false)
    (hB : ∀ s l, 1 + e₂ + (r true + r false) + (p true + p false) ≤
      K + b s l true + b s l false)
    (hC : ∀ s l, 1 + e₃ + (p true + p false) + (q true + q false) ≤
      K + c s l true + c s l false)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (he₃ : e₃ ≤ 1) :
    p true + p false + (q true + q false) + (r true + r false) + (e₁ + e₂ + e₃) ≤ 2 * K + 1 ∧
      (K % 2 = 1 →
        p true + p false + (q true + q false) + (r true + r false) + (e₁ + e₂ + e₃) ≤ 2 * K) := by
  have key := count_sum hAB hBC hCA hA hB hC
  refine ⟨by omega, fun hK => ?_⟩
  by_contra hne
  obtain rfl : e₁ = 1 := by omega
  obtain rfl : e₂ = 1 := by omega
  obtain rfl : e₃ = 1 := by omega
  have := count_even hAB hBC hCA hA hB hC (by omega)
  omega

end ThreeVertexLineCoverPseudolineArrangements
