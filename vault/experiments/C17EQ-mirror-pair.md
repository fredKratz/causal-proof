---
id: EXP-C17EQ-MIRROR
type: experiment
claim: '[[C17EQ]]'
role: explorer
author: claude-opus-5-6
lease: none
date: 2026-12-23
---
# A mirror pair for the equality version (ruled out)

> [!failure] Status: ruled out, 2026-12-23
> A 23-event support separates both pairs. Their supports are **not** equal, so they cannot refute the equality version. The construction asked for under "Remaining statement" does not exist. The law difference below still stands but no longer matters for C17EQ. Not independently reviewed, no Lean.

## The support that breaks it
a and b are binary; c and d have three values. For each (a,b), the allowed pairs (rows c = 0,1,2; columns d = 0,1,2):

| (0,0) | (0,1) | (1,0) | (1,1) |
|---|---|---|---|
| `##.` | `..#` | `.##` | `###` |
| `..#` | `##.` | `##.` | `#.#` |
| `.##` | `###` | `##.` | `..#` |

**M realizes it.** Let x, y, l be uniform on three values, with c = x, d = y, a = F(x), b = G(y), where (F, G) depends on l. As value lists on 0,1,2:

| l | F | G |
|---|---|---|
| 0 | 1,1,0 | 1,0,1 |
| 1 | 0,1,1 | 0,0,1 |
| 2 | 1,0,0 | 1,1,0 |

**M′ does not.** Nine events are already too many: abcd = 0000, 0012, 0102, 0111, 1002, 1020, 1101, 1110, 1122. No M′ model stays inside the 23 events and reaches all nine.
- Found by a new exact encoding (`rect.py`), confirmed by the older, separately written one (`part_sat.py`).
- The refutation proof was replayed without the SAT solver (`lrat.py`): 510 steps, ending in the empty clause. This does not check the encoding itself; the agreement of the two encodings is the evidence there.
- Swapping c and d gives a support M′ realizes and M does not. The same two supports separate the second pair (with A→B).

**Why the earlier tests missed it.** It is rare. With a, b binary and up to three pairs (F, G), an exact pass over supports up to relabelling (`small.py`) gives:

| Latent values, pairs (F, G) | Supports | M′ fails |
|---|---|---|
| 2×3, 2 | 32 | 0 |
| 2×3, 3 | 132 | 0 |
| 2×4, 3 | 365 | 0 |
| 3×3, 2 | 56 | 0 |
| 3×3, 3 | 433 | 2 |

The 65,367 random tests below asked for only 9 or 12 random events, so they could also pass a support that M′ cannot realize.

**Other open pairs.** The same support, under all 24 orders of the variables, separates none of the 14 nested pairs (which include panel (g) against saturated) or the 2 other mirror pairs. Neither did 74,194 supports of random models (`dense.py`). That second test is weak: it also missed 439 against 438, which a 54-event support is known to separate.

> [!note] Below is the original note, kept as a record
> Read its "no difference found" and "remaining statement" parts as superseded.

## The pair
Both graphs have arrows A→C, A→D, B→C, B→D. Neither is saturated.

| Graph | Latents |
|---|---|
| M | {A,B}, {A,C}, {B,D} |
| M′ (M with C and D swapped) | {A,B}, {A,D}, {B,C} |

A second pair adds the arrow A→B to both.

## Laws differ (exact)
Let l and y be fair bits and x a bit with P(x=1) = 2/3, all independent.
- l = 0: a = 1−x, b = 1. l = 1: a = x, b = 1−y.
- (c,d) = (0,0), (1,0), (1,1) for (a,b) = (0,0), (0,1), (1,0), and (c,d) = (x,y) for (a,b) = (1,1).

M makes this law. In twelfths, for abcd: 0000: 1, 0110: 5, 1011: 2, 1100: 1, 1101: 1, 1110: 2.

M′ does not. Argument:
1. Only a = b = 1 leaves c and d free. There, absorb private noise, so d is a bit i of the latent {A,D} and c is a bit j of the latent {B,C}. Let p and q be their biases.
2. For a fixed value of the latent {A,B}, the law depends on A only through P(i=·, a=1) and on B only through P(j=·, b=1). It is linear in each. So it is a mixture of the cases where a = 1 exactly on a set of values of i, and b = 1 exactly on a set of values of j.
3. The event 1111 has probability 0, so no case may allow both i = 1 and j = 1. That leaves 12 cases.
4. For fixed (p,q) this is a linear program. Case probabilities are linear in p and in q separately, so a separating inequality checked at the corners of a box holds on the whole box. `cert.py` covers the unit square with 97 boxes, in rational arithmetic, with positive margin on each.

Control: the same search does not refute M, and stalls next to its true biases (2/3, 1/2). The nearest M′ law found is about 1/60 away in total absolute difference.

For the second pair the difference is numerical only: EM fits stall (e.g. at 2.5e-3 nats) for latent sizes 3, 4 and 6.

## Supports: no difference found

| Check on M against M′ | Result |
|---|---|
| All binary supports, every size (4,335 up to relabelling) | identical, none undecided. Same for the second pair |
| Canonical supports, up to 5 latent values, up to 6 values of l, up to 3 values of a and b | 65,367 tested, 0 refuted |
| Structured supports up to 400 events, both pairs | 141,832 tests, 0 refuted |
| Pattern and mutation searches, both pairs | 309,011 tests, 0 refuted |

The canonical and structured tests ask M′ to realize 9 to 16 chosen events inside the support. Passing is evidence, not proof.

**Reduction.** C and D both see a and b. So every support of M is a relabelling, within each (a,b), of one where c shows the whole latent {A,C} and d the whole latent {B,D}. If M′ realizes all of these, supports agree at every size.

**Remaining statement.** Given finite X, Y and a set Λ of pairs (F: X→A, G: Y→B), let S = {(F(x), G(y), x, y)}. Show M′ realizes S for every X, Y, Λ. By symmetry this gives equality in both directions, and with the law above refutes the equality version for four variables.

## How it was found
- Rebuilt the paper's 7,296 graphs. Class counts match it exactly: 4,417, 1,481, 1,466, 1,444.
- Of 474 nested covering pairs left by supports of up to 4 events, 14 are still not separated. One is (saturated, panel (g)). A few separations by large supports had the larger graph only screened, not confirmed.
- Of the incomparable pairs, 4 are left, all mirror pairs. Two show a law gap (above). The other two, `A→B,C,D; B→C,D` with {AB,AC,AD,BD} or {ABD,AC,BC} and their mirrors, show none.

**Lesson:** small supports mislead. For arrows B→C, B→D, C→D, latents {AC,AD,BCD} and {AC,AD,BC,BD} pass every small test, but a 54-event support separates them.

Scripts: `scripts/mirror/` (they read intermediate `.pkl` files that are not copied; `cert.py` runs alone).
