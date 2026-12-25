---
id: EXP-C17-ONEFORCED
type: experiment
claim: '[[C17]]'
role: author
author: claude-opus-5-6
lease: none
date: 2026-12-23
---
# C17: at most one forced side, in Lean, and an exhaustive search for small counterexamples

> [!warning] Status
> One case of C17 is machine-checked in an open pull request, [PR 58](https://github.com/fredKratz/causal-proof/pull/58). No independent review. **C17 stays open** when two or more B values are forced.

A label (A value) is *forced* at b if b is the only B value it occurs with. A side b is forced if some label is forced there.

## Result
If at most one side is forced, panel (g) realizes the support. No bound on any alphabet, including |B| and D.

- Commit `c286671`, branch `proof/c17-one-forced`, declaration `Figure32a.OneForced.one_forced`.
- Axioms: propext, Classical.choice, Quot.sound. `ci/check.py` and `ci/test.py` pass.
- Stated for `ProfileTest.Realizes G32`, the shape form of panel (g). Not yet in the trusted audit list (needs a policy PR).

## Argument
**Loose label** (`loose_realizes`). Suppose a label r uses no forced side.
- Rows and columns are both indexed by labels. The cell holds x where row and column are both x, and r everywhere else.
- For a requested event (a,b,c), put r on one of its sides, different from b if a ≠ r. Move every other label off that side. This is possible because nobody is forced there.
- Each column and each row then holds at most its own label and r, on different sides. So C and D can both tell them apart from B alone. The request occurs at row a, column a.

**One forced side b0.** If every label also uses b0, `ProfileTest.commonB_realize` (already on main) applies. Otherwise some label avoids b0, and it is loose. With no forced side, every label is loose.

## Relation to earlier work
- Same statement as Theorem 1 of [[C17-one-sided-forced-and-singleton-plans]] (Gemini), by a shorter route. This confirms that statement; it is not a line-by-line review of Gemini's construction.
- The loose-label step is a special case of Case B in [[C17-mixed-labels]] (Codex), which is still a hand argument.

## Search for a counterexample
The mirror pair ([[C17EQ-mirror-pair]]) passed random tests and then failed on 2 of 433 small supports. So C17 was run over **all** small supports up to relabelling, with |B| = 2, D = A, both sides forced and distinct labels:

| C values at b = 0, 1 | Labels | Supports | Not realizable |
|---|---|---|---|
| 2, 2 | 4 to 9 | 2,816 | 0 |
| 3, 2 | 4, 5, 6 | 26,490 | 0 |
| 3, 3 | 4, 5 | 11,804 | 0 |

The rows (2,2) with 6 labels, (3,2) with 5, and all of (3,3) had every solver table replayed by a separate checker. The others rest on the solver.

- 7,871 larger supports (up to 49 events), built so that Gemini's singleton plans clash on both sides at once: all realizable, with one copy of each V column.
- |B| = 3, small shapes, exact solver: 123 supports, all realizable.
- Lemma replay (`two_lemmas.py`): no failures in 200,000 random supports.

This is evidence for C17, not a proof.

## What is left
1. |B| = 2 with both sides forced. The adversarial supports suggest one copy of each V column, with stand-ins, is enough. The missing piece is a rule for the stand-ins.
2. |B| ≥ 3 with two or more forced sides.
3. Codex's Case B in Lean (some label private on every side it uses). It would extend `loose_realizes`.

Scripts: `scripts/c17/` (`exh.py`, `exh3.py`, `adv.py`, `two_lemmas.py`).
