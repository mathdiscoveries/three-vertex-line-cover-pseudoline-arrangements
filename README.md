# Three-Vertex Line Cover in Pseudoline Arrangements (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Take at least three pseudolines in the real projective plane, not all through one point. Every two of
them meet in exactly one point and cross there. A vertex is a point on at least two of them. Let
`K ≥ 2` be an integer, and let `f(K)` be the largest number of pseudolines through at least one of
three distinct vertices, over all such arrangements with at most `K` vertices on every pseudoline and
all choices of the three vertices. Then

- `f(2) = 3`,
- `f(K) = 2K + 1` for even `K ≥ 4`, and
- `f(K) = 2K` for odd `K ≥ 3`.

A pseudoline here is a simple closed curve in the real projective plane with connected complement.
Nothing is assumed to be straight. Straight lines attain the maximum for every `K ≥ 2`. A pseudoline
through two or three of the chosen vertices is counted once. This package states and proves the
result in Lean 4 with Mathlib.

## Scope and Verified Claims

`Challenge.lean` states **3** theorems and `Solution.lean` proves **3 of 3**. None of them has a
hypothesis from the literature. There is no `sorry` outside `Challenge.lean` and no `native_decide`.
The only axioms of the proved theorems are `propext`, `Classical.choice` and `Quot.sound`.

1. `ThreeVertexLineCoverPseudolineArrangements.three_center_max`: the main theorem. For every integer `K ≥ 2`, over all
   arrangements of at least three pseudolines, not all through one point, with at most `K` vertices on
   every pseudoline, and all choices of three distinct vertices, the largest number of pseudolines
   through at least one of the three vertices is `3` for `K = 2`, `2K + 1` for even `K ≥ 4`, and `2K`
   for odd `K`. It contains the upper bound for every such arrangement and an arrangement that attains
   it.
2. `ThreeVertexLineCoverPseudolineArrangements.three_center_max_straight`: for every integer `K ≥ 2`, the same maximum,
   with the same conditions and the same value, over arrangements in which every pseudoline is a
   straight projective line.
3. `ThreeVertexLineCoverPseudolineArrangements.two_le_vertsOn`: if the pseudolines of an arrangement do not all pass
   through one point, every one of them contains at least two vertices. This is why `K` starts at `2`.

## Layout

- `Challenge.lean`: the definitions and the three statements, on top of Mathlib only.
- `Solution.lean`: the same three statements, proved by the library.
- `ThreeVertexLineCoverPseudolineArrangements/Defs.lean`: the definitions.
- `Lines.lean`: distinct straight lines form a pseudoline arrangement.
- `LogLift.lean`: two simple closed curves in the plane cannot meet in one point only and cross there.
- `Lift.lean`, `Separate.lean`, `Side.lean`: the lift of a pseudoline to the sphere and its two sides.
- `Signs.lean`: signs and rankings of the pseudolines through three vertices.
- `Count.lean`: vertices and triple points on the members of an arrangement, and the lemma from which
  theorem 3 follows.
- `Arith.lean`: the weighted sum of the inequalities and the parity of `K` in the case of equality.
- `Upper.lean`: the upper bound.
- `Grid.lean`: straight arrangements that attain it.
- `Main.lean`: the three compared theorems.
- `Sanity.lean`: for the definitions of the statement a test that holds and one that fails, and
  witnesses for the hypotheses.
- `HelperTests.lean`: the same two tests for the definitions that only the proofs use.
- `Verify.lean`: prints the axioms of 257 selected declarations of the library and of its tests, the
  three compared theorems among them. The local comparison of 16 definitions of `Challenge.lean` with
  the library is a separate check and is not part of this count.
- `BARRIERS.md`: the status of each theorem.
- `sources/lean-proof.md`: the proof that Lean checks and how it differs from the written proof.

## What was known

The lower bound `2K + 1` for even `K ≥ 4` was known from the square grid. For straight lines the values
for `K = 2, 3, 4` follow from published bounds on the number of all lines. The upper bound here concerns
the union of three pencils in nonpencil arrangements under the cap, including
nonstretchable arrangements. Akiyama and coauthors already give the degree
condition for even sizes including 2K at odd caps from five onward. Florek's
introduction describes three nonconcurrent supports for certain odd sizes
4k + 1. We claim no priority for the lower examples. The original search lacked
OpenAlex. The later paper search included its citing works.

## Prior Work and Antecedents

- Jan Florek, *[On Dirac and Motzkin Problem in Discrete Geometry](https://arxiv.org/abs/2501.18406)*, Graphs and Combinatorics 41 (2025), 54, Theorem 1. Noncollinear real points on three concurrent lines have maximum degree at least half their number rounded up. Dually this gives at most 2K covered straight lines for collinear centers.

- Tyler B. Hughes, *[Real Point Sets with Few Lines Through Every Point: All n >= 8 and Twelve Modulo-60 Families](https://hexagonmath.org/abs/2612.00175)*, hexagon:2612.00175 (2026), Section 3.1. The square grid of 4u + 5 straight lines with at most 2u + 2 vertices on each. It gives the lower bound 2K + 1 for even K ≥ 4.
- Ben D. Lund, George B. Purdy, Justin W. Smith, *[A Pseudoline Counterexample to the Strong Dirac Conjecture](https://arxiv.org/abs/1202.3110)*, Electronic Journal of Combinatorics (2014), Theorem 3. Arrangements of 18j + 7 pseudolines with at most 8j + 2 vertices on each.
- Adrian Dumitrescu, *[The Dirac–Goodman–Pollack Conjecture](https://arxiv.org/abs/2204.06101)*, Discrete & Computational Geometry 72 (2024), 728–742, doi:10.1007/s00454-023-00487-z, Theorems 8–10. A pseudoline with at least cn vertices, where one may take c = 1/845 for large n. This bounds the number of all pseudolines and not only of those through three vertices.
- Matthew E. Kroeker, Ben Lund, *[Ordinary lines, point degrees, and matroid density](https://arxiv.org/abs/2610.21415)*, Theorem 1.3. A point on many spanned lines, over the complex numbers. In the plane its dual gives at most 3(K − 1) straight lines, hence the bounds 3, 6 and 9 for K = 2, 3, 4. It does not cover pseudolines.
- Zeye Han, *[A Note on Weak Dirac Conjecture](https://arxiv.org/abs/1701.06266)*, Electronic Journal of Combinatorics (2017), Theorem 9. A point on at least ⌈n/3⌉ + 1 of the spanned lines. The dual statement gives at most 3(K − 1) straight lines. It does not cover pseudolines.
- Frank de Zeeuw, *[Spanned lines and Langer's inequality](https://arxiv.org/abs/1802.08015)*, Corollary 1.2 and Construction 1.3. A point on at least (n + 3)/3 spanned lines, over the complex numbers, and a complex configuration on three lines with equality. Its dual has 3K − 3 complex lines, more than 2K + 1 for K > 4.
- Valentin Brimkov, *[On Guarding Line Arrangements](https://arxiv.org/abs/2611.02046)*, Theorem 2. A line with at least ⌈n/3⌉ + 1 vertices, for straight lines. The triangle and the triangle with its medians are the examples for K = 2 and K = 3.
- J. Akiyama, H. Ito, M. Kobayashi, G. Nakamura, *[Arrangements of n points whose incident-line-numbers are at most n/2](https://doi.org/10.1007/s00373-011-1023-4)*, Graphs and Combinatorics 27 (2011). Sets of n points with every point on at most n/2 of the spanned lines. Only the abstract was read. A version from JCCGG 2009 is at https://www.jaist.ac.jp/~uehara/JCCGG09/submissions/jccgg2009_submission_56.pdf.
- Rutger Campbell, Matthew E. Kroeker, Ben Lund, *[Characterizing real-representable matroids with large average hyperplane-size](https://arxiv.org/abs/2410.05513)*, Main theorem. The average size of a hyperplane of a real-representable matroid.
- Jacob E. Goodman, *[Proof of a conjecture of Burr, Grünbaum, and Sloane](https://www.sciencedirect.com/science/article/pii/0012365X80900965)*, Discrete Mathematics 32 (1980), 27–35. Duality for arrangements of pseudolines. Only the abstract was read.
- Stefan Felsner, Jacob E. Goodman, *[Pseudoline arrangements](https://www.csun.edu/~ctoth/Handbook/chap5.pdf)*, Handbook of Discrete and Computational Geometry, Chapter 5, Theorems 5.1.4 and 5.1.5. A survey. Every arrangement of pseudolines is isomorphic to a wiring diagram, a fact this package does not use.
- Marcus Schaefer, *[A Proof of Levi's Extension Lemma](https://arxiv.org/abs/1910.05388)*, Theorem 1.1. An arrangement of pseudolines can be extended through two points that are not on one pseudoline. This package does not use it.

## Verification

```sh
lake build ThreeVertexLineCoverPseudolineArrangements ThreeVertexLineCoverPseudolineArrangements.Sanity Solution
lake env lean ThreeVertexLineCoverPseudolineArrangements/Verify.lean
```

Companion archive page:
https://mathdiscoveries.org/results/three-vertex-line-cover-pseudoline-arrangements

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` lists shipped files whose bytes differ from those digests: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.
