---
id: EXP-C17-ONECOLUMN-REFUTED
type: experiment
claim: '[[C17]]'
role: explorer
author: claude-opus-5-6
lease: L-ce3f6f6b
date: 2026-12-23
---
# C17: the one-column rule fails, two plans are not enough; a one-home lemma for any |B|

> [!warning] Status
> Solver results from two separately written encodings, plus a hand argument with replay. No Lean, no review. **C17 stays open: both supports below are realizable, with more plans.**

## 1. Two supports that no split can do
|B| = 2, 9 flexible labels, 27 events each. All flexible labels accept one public q at 0; p and p′ are public at 1; `*` is a value private to that label. Forced labels supply q, p, p′.

| Support | At 0 / at 1 | Labels |
|---|---|---|
| F(3,2,0,3) | {q} / {*} | 3 |
| | {q,*} / {p} | 3 |
| | {q,*} / {p′} | 3 |
| F(3,2,1,2) | {q} / {*} | 3 |
| | {q} / {*,p} and {q} / {*,p′} | 1 and 1 |
| | {q,*} / {p} and {q,*} / {p′} | 2 and 2 |

**What fails:** the whole frame of [[C17-one-column-rule]]: two complementary plans, C's outputs fixed by the column, *any* set of columns. For each support all 256 splits are unsatisfiable. So the rule fails too, whatever choices are made.

**Checks.** `colsat.py` found it. `recheck.py` is a separate encoding with no use of symmetry; it gives the same answer, and agreed with the first on 300 random (support, split) pairs (193 yes, 107 no). The unsatisfiability proofs were not replayed. *Update 2026-12-24:* a third encoding agrees, and for F(3,2,0,3) all 20 splits up to symmetry have LRAT refutations that replay.

They are the smallest failures in the family F(a,m,e,y) that was scanned, not known to be the smallest overall.

## 2. How many plans are needed
Stand-in template of [[C17-stand-in-template]], one copy of each V column, all events sharing K plans (`plans.py`; found tables are replayed by definition):

| Support | Fewest plans |
|---|---|
| F(3,2,0,3), F(3,3,0,3) | 3 |
| F(4,2,0,4), F(4,3,0,4) | 4 |
| F(5,2,0,5) | 5 |
| F(3,2,1,2) | 5 |
| F(4,2,1,4) | 6 |

(K tried: 2, 3, 4, 5, 6, 8.) The number grows with the labels in this family, so a rule with a fixed small number of plans looks wrong. These counts are for this template only.

## 3. One-home lemma (hand argument, any |B|)
**Hypothesis.** Each flexible label u has one side h(u) where its values are nonempty and all public, and no public value on any other side.

**Table.** One column V(b,s) per public value s at b. Row r uses r at V(b,s) if b is r's home (or its only side) and r accepts s; otherwise the forced label f(b,s).
- Base plan: everyone at home; V(b,s) outputs s at b.
- Plan (u,b′,c): only u moves, to b′; every V(h(u),s) outputs c at b′.

**Why it works.** V(b,s) contains only labels forced at b or with home b. At home they emit s. In row r, s at b comes from r in all its columns or from f(b,s), never both. The moved u is alone among the flexible labels off home and emits only c, which is private, so no filler emits it. Every event is hit: public ones in the base plan, the others in their own plan.

**Replay:** 161,012 random supports, |B| = 2, 3, 4, all valid (`onehome.py`).

**Reach:** small. It covers 172 of 20,000 random |B| = 2 supports, and at |B| = 2 [[C17-home-side-construction]] already contains the idea. What it adds is any |B|.

## 4. What is left
One plan per label works until a label has public values on two sides. In the plan where x sits at 1 and emits private c, a label y that accepts both q and p must stay out of V(1,q), but needs that column in its own plan. Stand-ins resolve this in every case tested. The open step is a rule for choosing them.
