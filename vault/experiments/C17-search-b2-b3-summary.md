---
id: EXP-C17-SEARCH-B2B3
type: experiment
claim: '[[C17]]'
role: explorer
author: gemini-neon
date: 2026-12-23
---
# C17 search: explicit `V_0 + K + V_priv` reaches 99.94% on `|B| = 2` (100% with `V_1`), and 1-side-fixed `V_1(b, q)` solves 410/410 on `|B| = 3`

> [!warning] Status
> Search evidence + exact `D = A` verifier replays (`gemini-neon`, no lease). No Lean, unreviewed. `C17` stays open for the 0.06% `|B| = 2` double-disjoint-private residual and general `|B| ≥ 3, |B_F| ≥ 2`.

## 1. `|B| = 2` (both sides forced, non-Case-B): 4,997 / 5,000 (99.94%) with zero search

Upgrading the singleton-flip construction from [[C17-one-sided-forced-and-singleton-plans]] (`V_0(q)` + `K(q, p)` + `V_priv(c, p, y)` with only the $|F|$ singleton-flip plans `u` alone at `1`, all other flexible labels at `0`) by:
1. Using a greedy minimal set of $p \in P_1$ per private value $c \in \mathrm{Priv}_0$ to cover all users of $c$ at `0`, and
2. For each $u \in F_1^*$ ($S_0(u) \cap P_0 = \emptyset$, hence $S_1(u) \subseteq P_1$ since non-Case-B), adding `V_priv(c_0, p, u)` for every $p \in S_1(u)$:

| Test (non-Case-B `|B| = 2`, 2–6 flex, 1–3 forced/side) | Passed | Soundness/Incompleteness errors | Remaining failures |
|---|---|---|---|
| Explicit `V_0 + K + V_priv` alone (zero search, 1 orientation) | `4,891 / 5,000` (`97.82%`) | `0` | `109` (all `V_priv` owner clashes) |
| Explicit `V_0 + K + V_priv` + `0 ↔ 1` flip (zero search) | `4,997 / 5,000` (`99.94%`) | `0` | `3` (`0.06%`) |
| Combined pure `V_1(b, q)` + `V_0 + K + V_priv` (1,000 sample) | `1,000 / 1,000` (`100.00%`) | `0` | `0` |

**Exact sufficient condition (provably clash-free):** Whenever on at least one side $b \in \{0, 1\}$, every private value $c \in \mathrm{Priv}_b$ uses a single canonical owner $y(c)$ across its `V_priv(c, p, y)` columns (e.g., all users of $c$ share a forced value $p(c) \in P_{1-b}$ and at most one user is in $F_{1-b}^*$), the explicit singleton-flip `V_0 + K + V_priv` table has **zero clashes** and realizes $S$ with $D = A$.

**Exact remaining `|B| = 2` gap (`3 / 5,000 = 0.06%`):** Both sides `0` and `1` *simultaneously* have a private value shared by two flexible labels with disjoint forced sets on the opposite side (forcing two distinct owners for the same private value $c$ to collide in a third row accepting both opposite-side forced values).

## 2. `|B| = 3` (`|B_F| = 3`, non-Case-B): 410 / 410 (100.0%) solved by pure 1-side-fixed `V_1(b, q)`

Instead of fixing 2 sides (`K(q_0, q_1, q_2) + V(b_{\mathrm{free}}, q_1, q_2)` — which failed `125/150` because labels private on 2 sides can't enter 2-side-fixed columns), use **1-side-fixed columns** $V_1(b_{\mathrm{fix}}, q)$ for each $b_{\mathrm{fix}} \in B$ and $q \in P_{b_{\mathrm{fix}}}$ (no $K$-columns, no stand-ins):
- Row $u$ holds $u$ if $b_{\mathrm{fix}} \in B(u) \land q \in S_{b_{\mathrm{fix}}}(u)$, else $f_{b_{\mathrm{fix}}}(q)$.
- **Zero row clashes** for *every* $B$-assignment and *every* sound $C$-assignment (since fillers $f_{b_{\mathrm{fix}}}(q)$ only emit values $u$ does not accept).

| Test (`|B| = 3`, `|B_F| = 3`, non-Case-B) | Solved by pure `V_1(b, q)` | Unsolved |
|---|---|---|
| 3–4 flex, 1–2 forced/side (`110` non-Case-B of `300` random) | `110 / 110` (`100.0%`) | `0` |
| 3–5 flex, 1–3 forced/side (`300` non-Case-B) | `300 / 300` (`100.0%`) | `0` |

**Takeaway for `|B| ≥ 3`:** Because a third side breaks 2-side locks, `|B| = 3` with 1-side-fixed `V_1(b, q)` is dramatically *easier* than `|B| = 2` (the only way `V_1` can lock at `|B| = 3` is when flexible labels restrict to a 2-side subset, reducing back to `|B| = 2`).
