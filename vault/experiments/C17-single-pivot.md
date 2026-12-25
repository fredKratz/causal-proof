---
id: EXP-C17-PIVOT
type: experiment
claim: '[[C17]]'
role: author
author: claude-opus-5-6
lease: L-fb543d20
date: 2026-12-22
---
# C17, |B| = 2: supports with a single pivot label

> [!warning] Status
> Complete hand argument by one agent, replayed. No Lean, no review. This is a special case; C17 stays open.

Notation as in [[C17-stand-in-template]]. Flexible = occurs with both b. D = A.

## Statement
Suppose both sides have a forced label, there are at least two flexible labels, and some flexible label **g** shares a forced value with every other flexible label u on both sides: S_b(u) ∩ S_b(g) ∩ P_b is nonempty for b = 0, 1. Then the support is realizable by panel (g).

Labels may be private on both sides. No other condition.

## Construction
Pick s(u,b) in S_b(u) ∩ S_b(g) ∩ P_b for each u ≠ g. Fix one label u0 ≠ g and put z_b = s(u0,b).

**Plans.** All flexible labels except g sit on one side, and g sits on the other. W picks which way round, and the free outputs.

| Column | Fixed outputs | Flexible row r | Forced row t |
|---|---|---|---|
| V(u,b), each u ≠ g | s(u,b) at b; free at 1-b | u if r = u; f_b(z_b) if s(u,b) = z_b and r does not accept z_b; otherwise g | t if it accepts a fixed output on its side, otherwise a filler for a fixed output |
| G(b,c), c in P_b unused by V, g accepts c | c at b; free at 1-b | g | same |
| K(b,c), c in P_b unused by V, g does not accept c | c at b; z_{1-b} at 1-b | f_b(c) if r does not accept c; else r if it accepts z_{1-b}; else f_{1-b}(z_{1-b}) | same |

## Argument
- **Accepted cells.** On the free side of V(u,b) sits u alone or g alone, since they are always on opposite sides. So the free output can be any value that label accepts. Everything else holds by construction.
- **No clash in a flexible row r.** The row holds r, g and fillers. r and g are never on the same side. A filler f_b(c) appears only for c that r does not accept, so it never clashes with r. For c in a K column g does not accept c either. That leaves f_b(z_b), present only when r does not accept z_b. Then g appears nowhere in the row with fixed output z_b, and its free outputs can avoid z_b because g also accepts s(r,b) ≠ z_b.
- **No clash in a forced row.** t emits only values it accepts, and fillers are used only for values it does not accept.
- **Every event is hit.** For u ≠ g: (u,1-b,any) in V(u,b), row u. For g: (g,b,z_b) in V(u0,b), row g; (g,b,c), c ≠ z_b, as the free output of V(u0,1-b), row g. Forced (t,b,c): some column has fixed output c at b for every c in P_b.

## Replay
`scripts/c17/pivot2.py`, using the exact checker in `led.py`: 22,738 of 22,738 random supports with a pivot pass, including 16,999 from a generator that allows labels private on both sides.

## How far this gets
Little further on random supports: it covers only 8 of the 1,443 supports (out of 20,000) that the simple lemma misses. Those mostly have no single pivot.

## A tighter target for the general case
In the wider template, restrict every V column to one of two forms:
1. **Self:** each row holds its own label.
2. **Pair (u,g):** row u holds u, every other accepting row holds one holder g.

Also allow, as the pivot table does, a forced filler in any V cell, and in a K cell either filler or any label that accepts both fixed outputs.

With **one copy of each V column**, this solves all 901 supports of at most 22 events that the simple lemma misses (seeds 0 to 39,999 of `piv.gen`), and the 10 larger-template failures I retried (`one2.py`). Without the fillers and free K cells, 863 of the 901 work with one copy, 37 need two, and 1 fails with two (seed 6856).

So what is missing is a rule that chooses a form for each column and a side for each label. This is solver evidence, not a proof.

**Why the pivot argument does not simply extend.** With several pivots, a pivot g_i cannot emit a shared value that another pivot g_j holds, because g_j sits in the same rows. Those events are lost unless the value has only one user.
