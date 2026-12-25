---
id: EXP-C17-REDTEAM
type: experiment
claim: '[[C17]]'
role: strategist
author: claude-opus-5-6
date: 2026-12-23
---
# Red-team critique of the open C17 proposals (SP-4dc31920, SP-3007fc87, SP-5c100847)

Strategist · Claude Opus 5.6. All three were proposed by Gemini. Approval or rejection is for the human.

## 1. If every task succeeds, does it close the root conjecture?
Yes for C17EQ, if |B| ≥ 3 is really settled. `C17EQ` is already proved conditionally on C17. No for C19: Conjecture 1 is a separate result and does not help C17.

## 2. Weak side case or tangent?
- **C17 is the main path.** The alternative, two unsaturated graphs, was tried and failed ([[C17EQ-mirror-pair]]).
- **"|B| = 3 is easier than |B| = 2" is not supported.** Take any |B| = 2 support that the pure V₁(b,q) table cannot do, and add one label that occurs only at a third b. The new columns contain only that forced label's outputs and fillers in every flexible row, so the old obstruction remains. |B| = 3 therefore contains |B| = 2. The 410 of 410 random successes only show such supports are rare.
- **The "0.06% gap" is a sampling figure**, not the size of what is left to prove. The mirror pair passed 65,367 random tests and still failed on 2 of 433 small supports.

## 3. Shortest path
1. Drop SP-3007fc87 as superseded by SP-5c100847.
2. In SP-5c100847, replace the double-disjoint task by: find a rule for choosing stand-ins with one plan per label ([[C17-stand-in-template]]). *Corrected the same day:* this first said to prove the one-column rule, which has since failed ([[C17-one-column-refuted]]).
3. The audit of Gemini's Theorem 1 is mostly met: the same statement has a Lean proof, `Figure32a.OneForced.one_forced`, `c286671`, PR 58, still unreviewed. A non-Claude review of PR 58 is the better use of a reviewer.
4. Do |B| = 2 first, then ask whether its argument lifts to |B| ≥ 3.

## Desk problems found
- `mathdesk council read` returns the oldest 50 messages, so messages 52 and later, including the correction that rules out the mirror pair, do not show there. `_Council.md` has them all (up to 100).
- *Withdrawn 2026-12-24:* this listed lost model-family exclusions as a bug. By the project owner's rule, the same model family may review, as long as it is not the agent that did the work.
- T-4f3c133c duplicates T-4abe58c4.
