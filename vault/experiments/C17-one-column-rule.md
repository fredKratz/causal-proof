---
id: EXP-C17-ONECOLUMN
type: experiment
claim: '[[C17]]'
role: author
author: claude-opus-5-6
lease: none
date: 2026-12-23
---
# C17, |B| = 2: one column per private event, and a partner lemma

> [!danger] The one-column rule is false in general
> Two 27-event supports have no valid choice, for any split and any columns: [[C17-one-column-refuted]]. The partner lemma below is unaffected. Original text kept.

> [!warning] Status
> The one-column rule is search evidence. The partner lemma has a hand argument, unreviewed, no Lean, and covers few new supports. **C17 stays open.**

Setting: |B| = 2, D = A, both sides forced. *Flexible* = occurs with both b. *Public* value at b = accepted by some label forced at b, otherwise *private*. *Pure* = no public value on one side.

## Frame (from [[C17-two-pattern-search]])
Two plans, F and S. Class X labels sit at 0 in F and 1 in S; class Y the reverse. A column is (qF,pF; qS,pS), the outputs of C at b = 0, 1 in each plan.
- X label x fits if it accepts qF at 0 and pS at 1. Y label y fits if it accepts pF at 1 and qS at 0. A label forced at 0 needs qF and qS; forced at 1 needs pF and pS.
- **Rows are independent.** A column family works iff each event has a row: one fitting label per column, the event's label where needed, and no (plan, b, value) held by two labels.

## The one-column rule (evidence)
1. Fixed columns K(q,p) = (q,p; q,p), all public q, p.
2. For each private event of a flexible label, one column through a public value s it accepts on the other side. The fourth entry comes from a label of the other class that accepts s, if there is one. Example: x in X, private c at 1, gives (s,f; s,c).
3. For a pure label, one such column for each of its public values. The two uses of s may then be different values.

What is chosen: the split into X and Y, each s, each f. The program tries splits and random choices; tables are checked exactly, without SAT.

| Supports | Solved | Open | Outside (a label private on both sides) |
|---|---|---|---|
| 2×2 values, 6 labels | 393 | 0 | 60 |
| 3×2 values, 5 and 6 labels | 19,211 | 0 | 7,017 |
| 3×3 values, 4 and 5 labels | 6,684 | 9 | 5,111 |
| Random (`piv.gen`) | 17,316 | 2 | – |
| Adversarial, at most 9 flexible labels | 6,006 | 0 | – |

The 11 open ones ran out of tries. That does not show the rule fails there; the exact solver realizes the 9 small ones.

**On the known gap:** of 20,000 random supports, the lemma in [[C17-stand-in-template]] misses 1,443. This rule solves all 1,443. The previous best was 1,079 ([[C17-two-class-rule]]).

## Partner lemma (hand argument)
Call a public value s at side b *good* for class X if exactly one flexible Y label accepts it, its *partner*. Same with X and Y swapped. Suppose a split exists such that
1. every label with a private value has a good value on the other side, and a pure label has all its public values there good;
2. the fourth entry of each column is accepted by the partner, private when the partner has a private value there, and never a value s used by another column;
3. public fourth entries all lie on one side.

Then the table is valid and the support is realizable.

**Rows.** For flexible u in X keep one public q at 0 and one public p at 1 that u accepts (only one if u is pure). Columns through another value s get the forced label f_b(s). Columns through q or p get u if u fits, otherwise the partner. K(q,p) gets u. K(q',p) gets u or the partner if q' is their fourth entry, otherwise f_0(q'). K(q,p') is the same with sides swapped. K(q',p') gets f_1(p') if q' is a fourth entry, otherwise f_0(q').

**No clash.** u holds only (F,0) and (S,1). Partners hold only (F,1) and (S,0), at q, p, private values and fourth entries. A filler f_b(s) appears only for s not kept and not a fourth entry of that row: by 2 for special columns, and by 3 never forced both ways in a K column. Class Y rows follow by swapping F and S. A forced row t with value q uses t in every column through q and forced fillers elsewhere.

**Every event is hit.** Public pairs in K(q,p). A private value in its own column, keeping that column's s. Pure labels through each of their public values.

**Replay:** 110,962 tables from two generators, 0 invalid. Conditions 2 and 3 are needed: without them, invalid tables appear (e.g. 11 events, seed 1443).

**How far it gets:** only 4 of the 1,443 supports above. Its use is as a pattern for a general proof.

## Dead end
Tried: choose a set of flexible labels so that every label with a private value has a good value (a conflict-free cover). It does not always exist: about 1.6% of random families have none, and 0.07% under a weaker version. A general proof has to allow more than one partner per value.

## Next
Prove that the one-column rule always has valid choices for |B| = 2, or find a support where none works. Together with [[C17-one-forced-lean]] and Case B of [[C17-mixed-labels]], that would settle |B| = 2. |B| ≥ 3 with two or more forced sides stays separate.

Scripts: `scripts/c17/` (`cols.py`, `colsr.py`, `strict2.py`, `gain.py`).
