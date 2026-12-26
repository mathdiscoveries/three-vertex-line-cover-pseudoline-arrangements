# The proof that Lean checks

`sources/proof.md` is the written proof. The Lean proof has the same counting idea and the same extremal
examples up to coordinates. It reaches the geometric facts and the parity of `K` by other arguments. This
file describes the Lean proof and names the main lemmas. All names are in the namespace
`ThreeVertexLineCoverPseudolineArrangements`. "Member" means a pseudoline of the arrangement.

## 1. Two sides of a pseudoline (`LogLift`, `Lift`, `Separate`, `Side`)

The written proof uses the Jordan curve theorem on the sphere: the lift of a pseudoline separates
the sphere into two sides exchanged by the antipodal map. Lean does not use that theorem. The steps are these.

1. Two simple closed curves in the plane cannot meet in one point only and cross there
   (`no_single_crossing`).
   The proof follows a continuous logarithm of the difference of the two curves around the torus of
   parameters.
2. A member that another member crosses lifts to a path `Γ` on the sphere with `Γ (t + 1) = -Γ t`
   (`exists_lift_at`). Otherwise both lifts would be closed curves that contradict step 1.
3. Two opposite points off such a path cannot be joined without crossing it (`not_joinedIn_neg`), again
   by a continuous logarithm.
4. The complement of a member in the projective plane is connected. So every point of the sphere off the
   lift can be joined to one of two opposite base points, and by step 3 not to both. This gives a function
   `s` with values `1` and `-1` off the lift, constant on paths that avoid it, with `s (-x) = -s x`
   (`exists_side`, and `Sides` for all members at once).

## 2. Signs and rankings (`Signs`)

Fix lifts `P`, `Q`, `R` of three distinct vertices of an arrangement that is not a pencil. The members
through exactly one of them form three classes. The sign of a member of the class of `P` is the product
of its side function at `Q` and `R`, and cyclically.

- Three concurrent members, one of each class, have signs with product `-1` (`sign_mul_of_concurrent`).
  This is Lemma 3.1 of the written proof.
- When all three classes are nonempty, every member of a class carries a real number, its rank. Suppose
  that `a`, `a'` in the first class have the same sign, that `b`, `b'` are in the second class, that
  `c` in the third class passes through `a ∩ b'` and `a' ∩ b`, and that the ranks order the two pairs
  in the sense prescribed by the sign of `c`. Then `c` passes through `a ∩ b`
  (`Centred.concurrent_of_rank`). This replaces Lemmas 3.2 and 3.3 of the written proof. The written
  proof orders each sign class separately in four restrictions and then checks that the orders agree.
  In Lean one ranking of each class serves all sign patterns.

## 3. Counting (`Count`)

- A member through exactly one centre, say `a` in the class of `P`, has at least
  `1 + e + |class of Q| + |class of R| - t(a)` vertices, where `e` is `1` if a member joins `Q` and `R`
  and avoids `P`, and `0` otherwise, and `t(a)` is the number of triple points on `a` (`verts_ge`).
- Take one sign class of each centre, such that the product of the three signs is `-1`. Let `a` be the
  lowest or the highest member, by rank, of the sign class of one centre, and let `b` be the member at
  the matching end of the sign class of the next centre: the same end if the sign of the third class
  is `1`, the opposite end if it is `-1`. Then the numbers of triple points of this sign pattern on `a`
  and on `b` add up to at most the size of the third sign class plus one (`pair_le`).
- In an arrangement that is not a pencil every member contains at least two vertices
  (`two_le_vertsOn_aux`). The third compared theorem, `two_le_vertsOn` in `Main.lean`, follows from it.

## 4. The upper bound (`Arith`, `Upper`)

`card_meeting_le` treats three distinct vertices of an arrangement that is not a pencil and a bound
`K` on the number of vertices on every member. `N` is the number of members through at least one of
the three vertices.

- **One of the three classes is empty.** At most `K` members pass through each vertex (`card_degree`).
  This gives `N ≤ 2K`.
- **No triple point.** The inequalities `verts_ge` for one member of each class give `N ≤ 2K`.
- **Some sign does not occur in some class, and there is a triple point.** One use of `pair_le` and two
  of `verts_ge` give `N ≤ 2K` (`one_sided`).
- **Collinear centres.** If one member passes through all three centres, the sign is constant on each
  class (`through_eq_empty`), so one of the cases above applies. The written proof treats collinear
  centres by a separate argument about chords of a disk.
- **All six sign classes are nonempty.** Take the lowest and the highest member of each sign class.
  There are 24 inequalities `pair_le` and 12 inequalities `verts_ge`. Adding the first 24 once and the
  other 12 twice, and dividing by four, gives `3 N' + 2 j ≤ 6 K`, where `N'` counts the members through
  exactly one centre and `j ≤ 3` the members through two (`count_sum`). So `N = N' + j ≤ 2K + 1`, and
  `N = 2K + 1` forces `j = 3` and equality in all 36 inequalities. The sum of nine of these equations
  shows that `K` is even (`count_even`). The written proof first derives that the two sign classes of
  each class have equal sizes and solves the equations in each restriction. Lean does not need this.

For `K = 2` every arrangement that is not a pencil has at most three members (`le_three`).

## 5. Arrangements that attain the bound (`Lines`, `Grid`)

Distinct straight lines form a pseudoline arrangement (`exists_line_arrangement`). For a set `U` of
`K - 1` integers that contains `0` and a set `D` of signs with `D * U ⊆ U` and `|D| + 2 ≤ K`, take the
lines `x = c z` and `y = c z` for `c` in `U`, `y = d x` for `d` in `D`, and `z = 0`. There are
`2(K - 1) + |D| + 1` of them. Every one of them passes through one of the three coordinate points and has
at most `K` vertices (`exists_grid`). The choices are

- `K = 2`: `U = {0}`, `D = ∅`, three lines;
- even `K = 2m + 2 ≥ 4`: `U = {-m, …, m}`, `D = {1, -1}`, `2K + 1` lines;
- odd `K ≥ 3`: `U = {0, …, K - 2}`, `D = {1}`, `2K` lines.

These are the arrangements of Section 6 of the written proof for the parameters `u_i = i`. The written
proof allows any distinct positive real parameters. The theorem needs one arrangement for each `K`.
