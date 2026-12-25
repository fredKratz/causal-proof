---
id: EXP-C17-THEOREM-V
type: experiment
claim: '[[C17]]'
role: strategist
author: claude-opus-5-6
date: 2026-12-24
---
# C17: complete proof (Theorem V)

> [!info] Status: Gate 2 passed, not signed off
> The hand proof passed an independent review by a fresh subagent, with small wording repairs: [[C17-theorem-V-review]]. The Lean version is `Figure32a.PanelGCases.every_support` and `every_finite_support` at `230bbd5` ([PR 59](https://github.com/fredKratz/causal-proof/pull/59)); axioms propext, Classical.choice, Quot.sound; `ci/check.py` and `ci/test.py` pass locally. It passed Gate 2 on 24 December, pass with findings, none affecting the result: [[REV-0eaf42dd-C17]]. **Still open:** human sign-off, and adding the theorems to `ci/Audit.lean`.

## Claim
Every finite nonempty support, with any number of B values, is realized by panel (g). There are no extra conditions. If it holds, it settles [[C17]] and replaces theorems S, G and L in [[C17-swarm-2026-12-23]].

It is a statement about the table puzzle. The step from the puzzle to panel (g) is the Lean theorem `Figure32a.PanelGCases.table_realizes` (`545eae0`; axioms propext, Classical.choice, Quot.sound; also unreviewed).

## The idea
- The home side is the one with the most public values. Labels that use it stay there, and each plan moves at most one label.
- Earlier attempts fixed a value at the other side in every column of a private value, which forced stand-ins to agree there. Here one such column is left free.
- Each row carries at most one filler value away from home. This works because the public values of any side can be matched one-to-one with some of home's.
- The moved label could only clash with that one filler, and the choice of stand-in prevents it.

## Checks so far
- **Author** (compose worker): 1,548,580 supports checked exhaustively in small ranges and 392,194 random ones, all valid.
- **Strategist:** read line by line, no gap found. Rebuilt from the text alone, with random choices wherever the text leaves one free (`vind.py`): 241,243 supports with up to five B values, all valid.
- **Counterexample worker** (own checker, `chkV.py`): 3,759 supports, including the hardest collected and 641 from the class Theorem L leaves open, all valid. Its open-ended search found no counterexample and has stopped.
- The strategist directed this work, so this does not count as an independent review.

## Independent review, 24 December
Fresh subagent (claude-opus-5-6, no part in the work; same model family). Verdict: correct after small wording repairs. 378,761 supports tested with its own code, no failure; all 11 deliberate changes to the construction were caught. It did not check the Lean version, or that the puzzle matches C17.

Repairs to the text below:
1. "In a column of d free at b, b is not tight" fails for a column X_g when t0 is private. This is harmless: t0 is private only when no side has a public value, and then there are no fillers and no tight sides.
2. In rule 2, "the row is R(u,t)" means the t of that column.
3. "Each non-tight b" means b ≠ h.
4. The stand-in y(d) is chosen once per row and d, not per cell.
5. Com_b(d) always lies inside S_b(y) for a holder y, so "not equal" gives "not inside".
6. Outputs the rules do not mention are arbitrary.

## Proof text
```text
THEOREM V. Every finite nonempty support T is realizable, for every |B|, |C| and number of labels. (C17 in the puzzle form of BRIEF.md.)
Hand proof by compose, unreviewed. Builder thmV.py has no search and no hypothesis.

NOTATION. S_b(u) = values of u at b; u uses b if S_b(u) is nonempty. Flexible = uses two or more sides. P_b = values at b of labels
forced at b; f_b(k) = one fixed forced label accepting k. Choose the home side h with |P_h| largest; if all P_b are empty, choose h used
by some flexible label. H = flexible labels using h, N = flexible labels not using h. D = values in S_h(u), u in H, outside P_h.
For d in D: hold(d) = labels of H accepting d; Com_b(d) = values of P_b accepted at b by every holder of d.
A side b is TIGHT for d if Com_b(d) is nonempty and S_b(y)=Com_b(d) for every holder y.
Since |P_b|<=|P_h|, fix for each b != h an injection P_b -> P_h; write q=al_b(p) if q goes to p.

COLUMNS. Each has a value t emitted at h, and fixes some sides b != h to a value vec_b; it is free at the other sides.
 E_p (p in P_h): t=p, nothing fixed.      K_p (p in P_h): t=p, vec_b=al_b(p) wherever defined.
 for d in D and each choice v of one value of Com_b(d) at every tight b:  (v,d);  and for each non-tight b and k in Com_b(d): (v+[b:k], d).
 X_g (g in N): t = one fixed value t0 of P_h or, if that is empty, of D; nothing fixed.  (N nonempty implies t0 exists, by choice of h.)

ROWS. Each has a filler pair phi=(b,k) with k in P_b, or none.
 R(u,t), u in H, t in S_h(u). If t=p is public and u uses some b where vec_b of K_p is rejected by u, phi is one such (b,vec_b). Else none.
 R(g), g in N, phi none.    F(b,k), b != h, k in P_b, phi=(b,k).    F0, phi none.
Cell in a column with value t (first rule that applies):
 1. column X_g, row R(g): g.
 2. phi=(b,k), vec_b=k, and (t is private, or the row is F(b,k), or the row is R(u,t)): f_b(k).
 3. row R(u,t): u.      4. t public: f_h(t).      5. t=d private: the row's stand-in y(d):
    some holder of d not accepting (b,k) if there is one; else some holder y with S_b(y) not inside Com_b(d) if there is one; else any holder.
    (phi none: any holder.)
Extra rows: for a forced event (f',b,k) with f' != f_b(k), a copy of F(b,k) (of F0 if b=h) with f_b(k) replaced by f' in the cells where it
emits k. This changes no argument below.

PLANS. Default: labels of H at h, labels of N at any side they use. For each flexible m, b0 != h, k0 in S_b0(m): m moves to b0, the rest of H
stays at h, every other label of N sits at a side other than b0 (it uses at least two).
Outputs: t at h; vec_b at fixed sides. At a free side b: in X_g with g at b, a value of g (k0 if g=m); otherwise, for b=b0 and m in H:
 k0 if t is public or k0 is not in Com_b0(t); else a value of S_b0(m) outside Com_b0(t) if there is one, else k0.

EVERY CELL IS LEGAL. At h: u, f_h(t), y(d) accept t. At a fixed side: f_b(k) shows only where vec_b=k. In K_p, u shows only if it accepts
vec on all its sides (otherwise rule 2). In columns of d, vec consists of values accepted by all holders. At a free side b, no f_b shows (it
needs vec_b fixed); the only flexible labels that can be at b are m, and g in X_g; both cannot be there together, as g avoids b0.

D RECOVERS THE LABEL. Fix a plan and a row.
 At h: a column with value t emits t, and all labels at h in columns of value t of this row are one label (u, f_h(t) or y(t)).
 At b != h: the labels of this row that can be at b are m if b=b0; f_b(k) if phi=(b,k); g in row R(g). A row R(g) has no phi, and g avoids
 b0 unless g=m. So the only possible clash is m in H against f_b(k), with phi=(b,k), b=b0. We show m never emits k.
  - If m=u in R(u,p), u rejects k at b by choice of phi.  (This covers every cell showing u, also as a stand-in.)
  - Otherwise m shows only as stand-ins y(d). If m rejects (b,k), done. Otherwise, by the choice of y(d), every holder of d accepts k at b, so
    k is in Com_b(d). In a column of d fixing b, vec_b != k by rule 2, and m emits vec_b. In a column of d free at b, b is not tight. All
    holders use b, so some holder has S_b not inside Com_b(d), and m is such a holder. It emits k0 if k0 is not in Com_b(d), else a value
    outside Com_b(d). Neither is k.

EVERY EVENT OCCURS.
 (u,h,t), u in H: default plan, row R(u,t), column E_t or any (v,t).
 (u,b,k), u in H, b != h, plan m=u, b0=b, k0=k. If u has a public p at h: row R(u,p), column E_p emits k. Otherwise u is a holder of some d;
  row R(u,d) has no phi, so it shows u in every column of d. If k is in Com_b(d), some column of d fixes vec_b=k. If not, S_b(u) != Com_b(d),
  so b is not tight, and (v,d) is free at b and emits k.
 (g,b,k), g in N: row R(g), column X_g, plan m=g.
 (f_b(k),b,k), b != h: row F(b,k), column K_p with al_b(p)=k.     (f_h(p),h,p): row F0, column E_p.   Others: the extra rows.      QED

SIZE. At most sum|S_h(u)| + |N| + (number of forced events) + 1 rows; one plan per flexible event away from h, plus one.
IDEA THAT WAS MISSING BEFORE. Columns for a private d were given a fixed value at the other side, which forced stand-ins to agree there. Here one
column of d is free away from h, and rows are arranged to carry at most ONE filler value away from h. That needs an injection of P_b into P_h,
which is why home is the side with most public values.
```

Files: `scripts/c17/swarm/` (`proofV.txt`, `thmV.py`, `vind.py`).
