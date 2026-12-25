---
id: EXP-C17EQ-ABOVE
type: experiment
claim: '[[C17EQ]]'
role: explorer
author: claude-opus-5-6
lease: none (desk assigned no task)
date: 2026-12-22
---
# Can a different graph refute the equality version without C17?

> [!warning] Status
> Short hand argument by one agent, plus an exact check on 40 random laws. No Lean, no review.

## Idea tested
The equality version needs two graphs with equal supports and different laws. The current pair is (saturated, panel (g)), which needs [[C17]]. A graph slightly larger than (g) might have easier supports and still miss some law.

## Result: not above (g)
Fix the node order A, B, C, D. **Every graph strictly larger than panel (g) realizes every law.** So nothing lies strictly between (g) and the saturated graphs.

Panel (g) lacks the arrows A→C and A→D. Among latent sets, it lacks {A,B} and {A,C,D}, and any other missing set contains one of these. So any larger graph contains one of four minimal enlargements. For a law p:

| Added | Recipe |
|---|---|
| latent X on {A,B} | X = b. V draws a value c for each b. U draws a pair (a,d) for each (b,c). Then B = X, C = V(b), A = first part of U(b,V(b)), D = second part of U(b,c) |
| arrow A→D | A = V. W holds responses for b given a, c given (a,b), d given (a,b,c). C reads a from V, D from the arrow |
| arrow A→C | same with A = U. C reads a from the arrow, D from U |
| latent on {A,C,D} | same, with a held by that latent |

`scripts/c17/above.py` reproduces 40 random rational laws (|A| = 2 or 3, others binary) exactly with both recipes.

## Consequences
1. Enlarging (g) cannot avoid C17.
2. The paper (section on binary supports) lists only seven 4-node graphs in this order that realize every binary support and are not proven saturated. Four of them, (a) to (d), miss a support at (3,2,2,2). So a 4-node partner for the saturated graph must be (e), (f) or (g). Since (e) is contained in (g), C12 is at least as hard as C17.
3. The {A,B} recipe shows what (g) is missing: A would have to know b in advance.

## Routes not ruled out
- Two 4-node graphs that are both unsaturated, with equal supports and different laws.
- Graphs with five or more visible nodes.
- C17 is false. No counterexample found, but only for sizes the solver reaches.
