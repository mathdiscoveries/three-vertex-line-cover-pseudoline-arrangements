# Formalization Status (`ThreeVertexLineCoverPseudolineArrangements`)

**Remaining barriers: 0 of 3 compared theorems. External hypotheses: 0.**

All three compared theorems are proved in the library. The only axioms of these proofs are `propext`,
`Classical.choice` and `Quot.sound`, there is no `sorry` outside `Challenge.lean`, and there is no
`native_decide`.

| # | Compared theorem | Status | Modules |
|---|---|---|---|
| 1 | `three_center_max` | proved (unconditional) | `Upper` for the upper bound, `Grid` for the arrangements that attain it, `Main` |
| 2 | `three_center_max_straight` | proved (unconditional) | `Upper`, `Grid`, `Main` |
| 3 | `two_le_vertsOn` | proved (unconditional) | `Count`, `Main` |

No result from the literature is assumed. In particular the proof uses neither the Jordan curve theorem
nor Levi's extension lemma as a hypothesis. The facts about curves on the sphere that it needs are
proved in `LogLift`, `Lift`, `Separate` and `Side`.

## Earlier results and the scope of the proof

The following sources give constructions or bounds for comparison. None is
a hypothesis of any of the three library proofs.

- Hughes, *Real Point Sets with Few Lines Through Every Point*, §3.1,
  gives the square grid with both diagonals for even caps from four onward.
  Its smallest case is Grünbaum’s A(9,1). The library constructs its own
  witnesses in `Grid`.
- Akiyama, Ito, Kobayashi and Nakamura give the degree condition for even
  sizes from eight onward. Their conference account, case (i), does not
  specify a three-line cover in that statement. Florek’s introduction and
  Figure 1 describe nonconcurrent supports for some odd sizes 4k + 1.
- Florek, Theorem 1, gives the degree bound for points on three concurrent
  supports, whether or not their common point belongs to the set. By
  duality this bounds the straight-line cover by 2K for collinear centers.
- Han, Theorem 9, de Zeeuw, Corollary 1.2, and Kroeker and Lund,
  Theorem 1.3 in the plane, give point-degree bounds. Brimkov, Theorem 2,
  treats straight lines directly. The resulting bound of 3(K − 1) for
  straight arrangements suffices at caps two through four. The library
  proves the upper bound for pseudolines at every integer cap K ≥ 2.
