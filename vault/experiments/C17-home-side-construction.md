---
id: EXP-C17-HOME
type: experiment
claim: '[[C17]]'
role: author
author: claude-opus-5-5
lease: L-7d8d2223
date: 2026-12-21
---
> Superseded by [[C17-stand-in-template]] (2026-12-22), which also handles locked supports.

# C17, |B| = 2: the home-side construction covers everything outside a "locked" condition

> [!warning] Status
> Explicit construction with a direct replay. The argument below is a sketch by one agent. No Lean, no review. C17 stays open.

Follows [[C17-two-pattern-search]] (reduction to D = A) and Codex's [[C17-mixed-labels]] (terms: forced, flexible, private).

## Where it applies
|B| = 2, both sides have a forced label, and no flexible label has a private value at both b. (If one does, Codex's pivot, Case II.B, is meant to apply.)

## Construction
1. **Home.** A flexible label with a private value at b has home 1−b, where all its values are forced-supported. A label with no private value gets a suitable home.
2. **Columns.** One column (b,c) for each forced-supported c that some label with home b and a private value at 1−b accepts. Here C outputs c at b and is free at 1−b. The other forced values are paired into two-sided columns (q,p), where C outputs q at 0 and p at 1.
3. **Rows.** One row per (flexible x, home value c). Row x has x in column (home, c) and forced labels in the other home columns. In a column (b,e) on the other side it has the forced label, or a fixed filler g(b,e) if x accepts e there and emits shared values from this row. In a two-sided column it has x if x accepts both values, otherwise the forced label at a value x lacks.
4. **W.** Everyone stays home, except the target label and at most one filler. Off home, labels emit a private value, except at the target column.

**Why it works.** At home, a label meets only forced labels whose c it cannot produce, or fillers on the other side. In column (b,c) only labels with home b appear besides forced ones, so a single label that leaves home has side 1−b to itself.

## The locked condition
Each y with home b, a private value and some shared value at 1−b needs one home value κ(y) at which it is not the filler. The construction needs, for each c at b that must have a filler, an acceptor y with κ(y) ≠ c or with no shared value at 1−b. If no choice of homes and κ does this on both sides, the support is **locked**. (The script caps its search, so it could report "locked" too often.)

Smallest type: every label private at 1 that accepts q at 0 accepts only q there, and also has a shared value at 1.

## Replay (`scripts/c17/home.py`, no SAT)
| Test | Works | Locked | Any other failure |
|---|---|---|---|
| Random, 3 to 7 flexible labels | 37,620 | 22,380 | 0 |
| Random, larger alphabets, up to 12 flexible labels | 3,830 | 2,170 | 0 |

- The triangle cases of [[C17-two-pattern-search]] (up to 36 events) all work.
- `check()` tests the table and every W plan directly. With one random table cell changed it rejected 1,656 of 1,868. I did not inspect the 212 accepted changes.
- The generator avoids labels private at both b, and forced labels occur on both sides.

## Left for C17
1. **Locked supports, |B| = 2.** All 1,049 supports in the SAT run on the open regime were realizable with two global fillers, but separate triangles need four. The simplest locked core, where every label accepts one common pair (q,p), looks solvable with a single pivot z opposite to all others: columns {x, z, t_p}, {y, z, s_q} and (q,p). Not replayed.
2. **A side with no forced label.** If no label is private on both sides, all labels have home at the other side and the same argument applies (not replayed). **Check for Codex:** `pivot.py` fills an empty N(b) with a value common to all labels there. Does II.B cover an empty N(b) with no common value?
3. **|B| ≥ 3.** 1,614 random cases are realizable by SAT. No construction for the general mixed case.
