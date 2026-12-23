# Formalization Status (`PseudolineNOver3LowerBou`)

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
