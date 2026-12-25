---
id: EXP-C17-TWOCLASS
type: experiment
claim: '[[C17]]'
role: author
author: claude-opus-5-6
lease: L-a7d62dfe
date: 2026-12-22
---
# C17, |B| = 2: a duplicate reduction and a two-class rule

> [!warning] Status
> The reduction has a short hand argument, unreviewed. The two-class rule is a heuristic: it builds explicit tables that a checker verifies, but it does **not** cover every support. C17 stays open.

Notation as in [[C17-stand-in-template]] and [[C17-single-pivot]].

## Duplicate reduction
It is enough to treat supports where no two labels have the same accepted pairs (b,c), and no two values at the same b are accepted by the same labels.
- **Labels.** Given a table for T and a new label a' with the profile of a: add a copy of every row with a replaced by a', and give a' the side of a in every plan. Outputs and columns are unchanged, a' accepts what a accepts, and in a copied row a' replaces a everywhere, so no new clash.
- **Values.** Given a new value c' with the acceptors of c at b: add a copy of every plan with output c at b renamed to c'. Clashes depend only on which outputs are equal, so none appear.

The argument does not use |B| = 2. The lift was replayed on 938 supports with |B| = 2, all pass.

## Two-class rule
Split the flexible labels into two classes. In the main plans one class is at 0 and the other at 1, or the reverse. For a column V(u;b,s) serving label u, let L be the labels in u's class that accept s at 1-b, and R those in the other class. The column can be filled if one of these holds:

| Mode | Condition | Cells in accepting rows |
|---|---|---|
| A | L = {u} | rows in R hold u |
| B | R is nonempty and its labels share a value at b | rows in L other than u hold one g in R; rows in R hold themselves |
| C | all of L accept the target, and R is empty or shares a value at b | every row holds itself |

This handles each column alone. Two different stand-ins in one row can still clash, so the finished table must be checked.

## Results on supports the simple lemma misses
Out of 20,000 random supports, the lemma misses 1,443.

| Outcome (no merging) | Count |
|---|---|
| Explicit table found and checked | 1,079 |
| A valid split exists, no clash-free table found in 400 random tries | 330 |
| No valid split | 34 |

So about 98% of the 20,000 are covered by the lemma or this rule. Merging duplicates first changes little (run stopped by its time limit at 1,230 of 1,443: 966 solved, 232 without a clash-free table, 32 without a split).

## Smallest gap
The smallest supports without a split that I looked at are versions of one pattern, up to swapping sides and adding values:

| Label | b = 0 | b = 1 |
|---|---|---|
| x | q0, q1 | private |
| y | q0, private | p |
| z | q1 | p |

It is realizable. x must reach both q0 and q1 through V columns, because it has no forced value at 1. Three plans suffice on paper: x alone at 1, z alone at 1, y alone at 1, with y standing in for z in the column fixed at p. So two complementary plans with this table are too few.

## Open
1. Extend the rule beyond two plans so that it covers this pattern, and find a choice of stand-ins that provably avoids clashes.
2. The other C17 gaps: a side with no forced label, and |B| >= 3.

Scripts: `two.py`, `two2.py`, `dedup.py`.
