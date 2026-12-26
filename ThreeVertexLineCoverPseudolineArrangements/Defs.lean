/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Pseudoline arrangements in the real projective plane: definitions

The definitions used by the compared theorems: the projective plane, pseudolines, crossings,
arrangements, their vertices, and the pseudolines through a set of points.
-/

@[expose] public section

namespace ThreeVertexLineCoverPseudolineArrangements

/-! ## The real projective plane -/

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of Euclidean three-space. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- Two points of the unit sphere are equal or antipodal. -/
def SameOrAntipodal (x y : S2) : Prop := x = y ∨ x = -y

/-- The real projective plane: the unit sphere with antipodal points identified, carrying the
quotient topology. -/
abbrev RP2 : Type := Quot SameOrAntipodal

/-- The double cover from the unit sphere to the projective plane. -/
def toRP2 (x : S2) : RP2 := Quot.mk SameOrAntipodal x

/-- The projectivization of a linear subspace `W` of three-space: the points of the projective plane
given by the unit vectors in `W`. When `W` has dimension two, this is a straight projective line. -/
def projLine (W : Submodule ℝ E3) : Set RP2 := toRP2 '' {x : S2 | (x : E3) ∈ W}

/-! ## Pseudolines and arrangements -/

/-- A simple closed curve: the image of the circle under an injective continuous map. -/
def IsSimpleClosedCurve (L : Set RP2) : Prop :=
  ∃ γ : Circle → RP2, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = L

/-- A pseudoline: a simple closed curve in the projective plane whose complement is connected. -/
def IsPseudoline (L : Set RP2) : Prop := IsSimpleClosedCurve L ∧ IsConnected Lᶜ

/-- The curves `L` and `L'` cross at `p`: some local chart of the projective plane, defined on an
open neighbourhood of `p`, sends `p` to the origin of `ℝ × ℝ`, sends `L` to the first coordinate
axis and sends `L'` to the second coordinate axis. -/
def CrossAt (L L' : Set RP2) (p : RP2) : Prop :=
  ∃ e : OpenPartialHomeomorph RP2 (ℝ × ℝ), p ∈ e.source ∧ e p = (0, 0) ∧
    ∀ x ∈ e.source, (x ∈ L ↔ (e x).2 = 0) ∧ (x ∈ L' ↔ (e x).1 = 0)

/-- An arrangement of `n` pseudolines: `n` distinct pseudolines such that every two of them meet
in exactly one point and cross there. The curves need not be straight, or equivalent to straight
lines. -/
structure PseudolineArrangement (n : ℕ) where
  /-- The pseudolines. -/
  curve : Fin n → Set RP2
  /-- Every member is a pseudoline. -/
  isPseudoline : ∀ i, IsPseudoline (curve i)
  /-- The members are distinct. -/
  injective : Function.Injective curve
  /-- Two different members meet in exactly one point and cross there. -/
  cross : ∀ i j, i ≠ j → ∃ p, curve i ∩ curve j = {p} ∧ CrossAt (curve i) (curve j) p

namespace PseudolineArrangement

variable {n : ℕ}

/-- All the pseudolines pass through one point. -/
def IsPencil (A : PseudolineArrangement n) : Prop := ∃ p, ∀ i, p ∈ A.curve i

/-- The vertices: the points lying on at least two of the pseudolines. -/
def vertexSet (A : PseudolineArrangement n) : Set RP2 :=
  {p | ∃ i j, i ≠ j ∧ p ∈ A.curve i ∧ p ∈ A.curve j}

/-- The number of vertices lying on the `i`-th pseudoline. -/
noncomputable def vertsOn (A : PseudolineArrangement n) (i : Fin n) : ℕ :=
  (A.vertexSet ∩ A.curve i).ncard

/-- The pseudolines through at least one point of `S`, given by their indices. A pseudoline through
two or more points of `S` occurs once. -/
def linesMeeting (A : PseudolineArrangement n) (S : Finset RP2) : Set (Fin n) :=
  {i | ∃ p ∈ S, p ∈ A.curve i}

end PseudolineArrangement

end ThreeVertexLineCoverPseudolineArrangements
