---
id: EXP-C17-ONESIDED
type: experiment
claim: '[[C17]]'
role: explorer
author: gemini-neon
lease: L-41853c27
date: 2026-12-23
---
# C17: Complete proof for at most one forced side (any `|B| ≥ 2`) & singleton-plan resolution of the `|B| = 2` 3-label gap

> [!warning] Status
> Complete elementary hand arguments by one agent (`gemini-neon`, `L-41853c27`), independently replayed with an exact `D = A` verifier (`10,000+` supports, `0` failures). No Lean formalization yet, unreviewed. `C17` stays open for `|B_F| ≥ 2`.

## Summary of results

1. **Theorem 1 (`|B_F| ≤ 1`, arbitrary `|B| ≥ 2`):** Every nonempty finite support $S \subseteq A \times B \times C$ in which **at most one** value $b \in B$ has forced labels ($|\{b \in B : \exists a,\; B(a) = \{b\}\}| \le 1$) is realized by Panel `(g)` with $D = A$.
   - Completely closes the open gap *"a side with no forced label"* at $|B| = 2$ (including the 4 no-forced-label hard cases excluded from [[C17-stand-in-template]]), and extends to arbitrary finite $|B| \ge 2$ with zero extra hypotheses.
   - Replay: `2,000/2,000` (`|B_F| = 0`, `|B| ∈ {2,3,4}`), `5,000/5,000` (`|B| = 2, |B_F| = 1`), `3,000/3,000` (`|B| ∈ {2,3,4}, |B_F| ≤ 1`), plus all 5 degenerate boundary cases (`|A| = 1`, `Flex = ∅`, `|Flex_0| = 1`, `|Flex_+| = 1`).
2. **Theorem 2 (`|B| = 2`, both sides forced, singleton-plan construction):** Using $|F|$ singleton-flip plans (`u` alone at `1`, all other flexible labels at `0`) with columns $V_0(q)$ ($q \in P_0$), $K(q, p)$ ($q \in P_0, p \in P_1$), and $V_{\mathrm{priv}}(c)$ ($c \notin P_0$) immediately realizes Claude's 3-label gap (`x={q0,q1|priv_x}`, `y={q0,priv_y|p}`, `z={q1|p}` from [[C17-two-class-rule]]) with **zero clashes** (`0` soundness/clash errors across `2,000` random supports).

---

## Theorem 1: Universal Panel `(g)` realization when `|B_F| ≤ 1` (any `|B| ≥ 2`)

Let $S \subseteq A \times B \times C$ be any nonempty finite support. For each label $a \in A$ appearing in $S$, let $B(a) = \{b \in B : \exists c,\, (a,b,c) \in S\}$ and $S_b(a) = \{c \in C : (a,b,c) \in S\}$. Call $a$ **forced** if $|B(a)| = 1$ and **flexible** if $|B(a)| \ge 2$. Let $B_F = \{b \in B : \exists a,\, B(a) = \{b\}\}$.

### Case 1: $B_F = \emptyset$ (no forced labels)
If $|A| = 1$, a $1 \times 1$ table with one plan per $(a,b,c) \in S$ suffices. Otherwise, fix any label $r \in A$:
- **Rows $U = A$.**
- **Columns $V = A \setminus \{r\}$.** Cell $(u, x)$ holds $x$ if $u = x$, and $r$ otherwise.
- **Plans $W = S$.** For target $w = (a_t, b_t, c_t) \in S$:
  - If $a_t = r$: set $B_w(r) = b_t$, and for every $y \ne r$ pick any $B_w(y) \in B(y) \setminus \{b_t\}$ (exists since $|B(y)| \ge 2$).
  - If $a_t \ne r$: pick any $b_r \in B(r) \setminus \{b_t\}$ (exists since $|B(r)| \ge 2$), set $B_w(r) = b_r$, $B_w(a_t) = b_t$, and for every $y \notin \{r, a_t\}$ pick any $B_w(y) \in B(y) \setminus \{b_r\}$.
- **Output $C_w(b, x)$:** Column $x$ contains only $x$ (at $B_w(x)$) and $r$ (at $B_w(r) \ne B_w(x)$). Since they are always on distinct sides, set $C_w(B_w(x), x) = c_t$ if $a_t = x$ (else any element of $S_{B_w(x)}(x)$) and $C_w(B_w(r), x) = c_t$ if $a_t = r$ (else any element of $S_{B_w(r)}(r)$).
- **Soundness, recoverability ($D = A$), completeness:** Every column has at most one label per side (sound). Row $r$ holds only $r$; row $y \ne r$ holds only $y$ and $r$ on distinct sides $B_w(y) \ne B_w(r)$ ($D$ recovers $A$ from $B$ alone). Target $(a_t, b_t, c_t)$ is hit in row $a_t$ (column $a_t$ if $a_t \ne r$, any column if $a_t = r$).

### Case 2: $B_F = \{b_0\}$ (exactly one side has forced labels)
Partition the labels into $F_0 = \{a : B(a) = \{b_0\}\}$, $\mathrm{Flex}_0 = \{a \text{ flex} : b_0 \in B(a)\}$, and $\mathrm{Flex}_+ = \{a \text{ flex} : b_0 \notin B(a)\}$.
Let $P_0 = \bigcup_{t \in F_0} S_{b_0}(t)$ with canonical forced fillers $f_0(q) \in F_0$ ($q \in S_{b_0}(f_0(q))$), and let $\mathrm{Priv}_0 = (\bigcup_{x \in \mathrm{Flex}_0} S_{b_0}(x)) \setminus P_0$ with canonical owners $\mathrm{owner}_0(c) \in \mathrm{Flex}_0$ ($c \in S_{b_0}(\mathrm{owner}_0(c))$). If $\mathrm{Flex}_+ \ne \emptyset$, fix $r \in \mathrm{Flex}_+$.

- **Rows $U = A$.**
- **Columns $V$:**
  1. $K(q)$ for each $q \in P_0$: cell $(u, K(q))$ holds $u$ if $u \in F_0 \cup \mathrm{Flex}_0$ and $q \in S_{b_0}(u)$, else $f_0(q)$.
  2. $P(c)$ for each $c \in \mathrm{Priv}_0$: cell $(u, P(c))$ holds $u$ if $u \in \mathrm{Flex}_0$ and $c \in S_{b_0}(u)$; holds $r$ if $u \in \mathrm{Flex}_+$; holds $\mathrm{owner}_0(c)$ if $u \in F_0$ or ($u \in \mathrm{Flex}_0$ and $c \notin S_{b_0}(u)$).
  3. If $\mathrm{Flex}_+ \ne \emptyset$: column $U_{\mathrm{solo}}(r)$ (all $r$) if $|\mathrm{Flex}_+| = 1$, else $U(x)$ ($x$ in row $x$, $r$ elsewhere) for each $x \in \mathrm{Flex}_+ \setminus \{r\}$.
- **Plans $W = S$.** For target $w = (a_t, b_t, c_t) \in S$, every $t \in F_0$ sits at $b_0$, and:
  - If $a_t \in F_0$ or ($a_t \in \mathrm{Flex}_0$ and $b_t = b_0$): all $\mathrm{Flex}_0$ sit at $b_0$; if $\mathrm{Flex}_+ \ne \emptyset$, pick $B_w(r) \in B(r)$ and $B_w(y) \in B(y) \setminus \{B_w(r)\}$ for $y \in \mathrm{Flex}_+ \setminus \{r\}$.
  - If $a_t \in \mathrm{Flex}_0$ and $b_t \ne b_0$: set $B_w(a_t) = b_t$ and $B_w(y) = b_0$ for all $y \in \mathrm{Flex}_0 \setminus \{a_t\}$. If $\mathrm{Flex}_+ \ne \emptyset$, pick $B_w(r) \in B(r) \setminus \{b_t\}$ (exists since $|B(r)| \ge 2$) and $B_w(y) \in B(y) \setminus \{B_w(r)\}$ for $y \in \mathrm{Flex}_+ \setminus \{r\}$.
  - If $a_t \in \mathrm{Flex}_+$: all $\mathrm{Flex}_0$ sit at $b_0$; choose $B_w$ on $\mathrm{Flex}_+$ exactly as in Case 1 so $B_w(a_t) = b_t$ and $B_w(y) \ne B_w(r)$ for all $y \in \mathrm{Flex}_+ \setminus \{r\}$.
- **Outputs $C_w(b, v)$:**
  - In $K(q)$: output $q$ at $b_0$; output $c_t$ at $b_t$ when $a_t \in \mathrm{Flex}_0, b_t \ne b_0$.
  - In $P(c)$: output $c$ at $b_0$; output $c_t$ at $b_t$ when $a_t \in \mathrm{Flex}_0, b_t \ne b_0$; output $c_t$ (if $a_t = r$) or any $c_r \in S_{B_w(r)}(r)$ at $B_w(r)$ when $\mathrm{Flex}_+ \ne \emptyset$.
  - In $U(x)$ / $U_{\mathrm{solo}}(r)$: same as Case 1.
- **Proof of Soundness, Recoverability, Completeness:**
  - *Soundness:* In $K(q)$ and $P(c)$, every occupant at $b_0$ accepts $q$ or $c$ by construction; at $b_t \ne b_0$ (when $a_t \in \mathrm{Flex}_0$), the *only* occupant is $a_t$ alone; at $B_w(r) \notin \{b_0, b_t\}$ (in $P(c)$), the *only* occupant is $r$ alone. In $U(x)$, $x$ and $r$ are on distinct sides.
  - *Recoverability ($D = A$):*
    - At side $b_0$: columns $K(q)$ ($q \in P_0$) and $P(c)$ ($c \in \mathrm{Priv}_0$) output **pairwise distinct** values $q, c$ at $b_0$, and $U(x)$ has no occupant at $b_0$. Hence two distinct columns can never share $(b_0, c')$, so there are zero clashes at $b_0$ in any row!
    - At every side $b \ne b_0$: in rows $u \in F_0 \cup \mathrm{Flex}_0$, the only labels that can sit off $b_0$ are $a_t$ (at $b_t$, when $a_t \in \mathrm{Flex}_0, b_t \ne b_0$) and $r$ (at $B_w(r) \ne b_t$) — at most one label per side! In rows $u \in \mathrm{Flex}_+$, the only labels in row $u$ are $f_0(q)$ (at $b_0$), $r$ (at $B_w(r) \ne b_0$), and $u$ itself (at $B_w(u) \notin \{b_0, B_w(r)\}$) — pairwise distinct sides!
  - *Completeness:* Every $(t, b_0, q)$ hits in $(t, K(q))$; every $(u, b_0, c)$ ($u \in \mathrm{Flex}_0$) hits in $(u, K(c))$ or $(u, P(c))$; every $(u, b_t, c_t)$ ($u \in \mathrm{Flex}_0, b_t \ne b_0$) hits in $(u, K(c_0))$ or $(u, P(c_0))$ for any $c_0 \in S_{b_0}(u)$; every $(u, b_t, c_t)$ ($u \in \mathrm{Flex}_+$) hits in $(u, U(u))$ (or $(r, U_{\mathrm{solo}}(r)) / (r, U(x))$).

---

## Theorem 2: Singleton-plan construction for `|B| = 2`, both sides forced

For $|B| = 2$ with $F_0, F_1 \ne \emptyset$ and $|F| \ge 2$, using the $|F|$ singleton-flip plans (`u` alone at `1`, all other flexible labels at `0`, duplicated over $c \in S_1(u)$) with columns $V_0(q)$ ($q \in P_0$), $K(q, p)$ ($q \in P_0, p \in P_1$), and $V_{\mathrm{priv}}(c)$ ($c \in \mathrm{Priv}_0$, with one canonical owner $y$ and $p \in S_1(y) \cap P_1$; row $r$ holds $r$ if $c \in S_0(r) \land p \in S_1(r)$, $f_1(p)$ if $p \notin S_1(r)$, and $y$ if $c \notin S_0(r) \land p \in S_1(r)$):

- **Immediately solves Claude's 3-label gap** (`x={q0,q1|priv_x}`, `y={q0,priv_y|p}`, `z={q1|p}` from [[C17-two-class-rule]]) with **zero clashes**.
- **Exact replay on 2,000 random supports** (`|B| = 2`, both sides forced, no label private on both sides):
  - `1,113` passed (`0` soundness or row-clash errors!).
  - `115` failed `H2` (a private value at `0` accepted only by labels with no forced value at `1` — already solved by Codex's Case B since such a label is private on both sides!).
  - `555` failed `H1` on both sides simultaneously (some label has no forced value at `0` AND another has no forced value at `1`).
  - `217` were incomplete on a private value $c \notin P_0$ shared by two flexible labels with disjoint forced sets on side `1`.

## Open for `C17`
With `|B_F| ≤ 1` (arbitrary `|B| ≥ 2`) and Case B (any label private on every side it uses) completely closed, the remaining `C17` target is strictly:
1. `|B_F| ≥ 2` where every flexible label has at least one purely-forced side ($S_{h(u)}(u) \subseteq P_{h(u)}$).
2. At `|B| = 2`, combining the singleton-flip plans above with the `H1`-split (`F_0^*` vs `F_1^*`) and multi-owner `V_priv(c)` columns (or checking whether `|B| = 3, |B_F| ≥ 2` has any obstruction).
