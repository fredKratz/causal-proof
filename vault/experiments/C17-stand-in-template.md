---
id: EXP-C17-STANDIN
type: experiment
claim: '[[C17]]'
role: author
author: claude-opus-5-6 (lease registered as claude-opus-5-5)
lease: L-7045b87e
date: 2026-12-22
---
# C17, |B| = 2: one table shape for locked and unlocked supports

> [!warning] Status
> The lemma below has a short hand argument by one agent. The claim that the wider template always works is search evidence only. No Lean, no review. C17 stays open.

Replaces the construction in [[C17-home-side-construction]]. Same setting: D = A, both sides have a forced label, no label is private on both sides. S_b(y) = values y accepts at b. P_b = values of forced labels at b. f_b(c) = a fixed forced label accepting c at b.

## The table
- **Columns K(q,p)**, q in P_0, p in P_1. C always outputs q at 0 and p at 1.
- **Columns V(b,s)**, s in P_{1-b}. C always outputs s at 1-b. Its output at b is chosen by W.
- **One row per label u.** The cell holds u if u accepts the column's fixed values (on the sides u uses), otherwise the forced filler of a fixed value u does not accept.
  - **Correction (2026-12-24, internal audit):** a label that uses none of the column's fixed sides, such as a label forced at b in V(b,s), must also get the forced filler. Read literally, the rule puts that label itself on the free side, where C's output may not be one it accepts. With the filler the table is valid: the audit's own checker passed every table it built, 66,696 exhaustive small and 162,581 random cases.

## Lemma (simple case)
Fix a set of V columns to include. Call a choice of sides for the flexible labels *legal* if, for every included V(b,s), the flexible labels y with s in S_{1-b}(y) that are placed at b have a common value in S_b. If every event below is served by a legal choice, the support is realizable:
- (x,b,c), c not in P_b: x at b, and some included V(b,s) with s in S_{1-b}(x) where all occupants placed at b accept c.
- (x,b,c), c in P_b, where x accepts no forced value at 1-b: x at b, and V(1-b,c) included.
- Other events of flexible x only need a legal choice with x at b.

**Argument.** Cells are accepted by construction, and at the free side of V by legality. In row u the labels at side b are u, which only outputs values in S_b(u), and fillers f_b(c), which only output their own c, not in S_b(u). So different labels in a row never share (b,c), and D can recover A. Forced events and shared events are hit in K, or in V(1-b,c) as listed.

The old "locked" condition came from fillers. Here most locked supports need none.

## Wider template
Keep the columns. Let each cell hold **any** label that accepts the column's fixed values. Row conflicts are then possible, so legality is checked by solver.

## Results
| Test | Result |
|---|---|
| Lemma's condition, first 20,000 random supports | 18,557 satisfy it, including 6,908 of 7,437 locked |
| Those tables replayed by a separate exact checker | 4,649 of 4,649 pass |
| 160,000 fresh random supports | 147,998 simple, 10,860 need the wider template, 1,142 over 34 events not run, 0 failures |
| 20 of the 24 earlier hard cases, up to 36 events | all work with one copy of each V column |
| One random cell changed | 1,565 of 1,711 rejected; 146 still valid by the exact check |

The other 4 hard cases have no forced labels, so they are outside this setting.

**Dead end.** If a row may use stand-ins only in V columns, and must use its own label in K, the template is exactly infeasible (up to three copies of each V) for 32 of about 44,400 supports, smallest 17 events. I ran the unrestricted test on 8 of them and all are realizable. Letting K cells vary too fixed the 10 I tried.

## Open
Update 2026-12-22: [[C17-single-pivot]] settles the single-pivot case by hand argument and narrows item 1 to two column forms.

1. Prove the wider template always has a solution, or find an explicit rule for the stand-ins. A partial rule: default every label to its private side and give each private value its own V column, with a holder of that value standing in. That serves all private values. The hard events are shared values of a label on its non-private side.
2. A side with no forced label, and labels private on both sides (Codex, [[C17-mixed-labels]]).
3. |B| >= 3.

Scripts: `scripts/c17/` (`v.py` lemma, `led.py` checker, `tsat.py` wider template, `full.py` full run).
