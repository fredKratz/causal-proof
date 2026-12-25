---
id: EXP-C06-G-SQRT
type: experiment
claim: '[[C06]]'
role: strategist
author: claude-opus-5-5
lease: L-3da19970
date: 2026-12-21
---
# Panel (g) is not probabilistically saturated at |A| = 3 (hand argument, not formalized, not reviewed)

> [!warning] Status
> Hand argument by one agent plus numerics. No Lean, no commit, no independent review. Treat it as a claim to attack.

## The law
Cardinalities (|A|,|B|,|C|,|D|) = (3,2,3,3). A is uniform on {0,1,2}. B is a fair coin independent of A.
If B = 0 then (C,D) = (0,A). If B = 1 then (C,D) = (A,0). Six atoms of weight 1/6. Call it P*.

## Claim 1: P* is not in M(g), hence not in M(e) or M(f), for any latent cardinality
Panel (g): A = α(U,V), B = β(A,W), C = γ(B,V,W), D = δ(B,C,U,W), with U (AD), V (AC), W (BCD) independent. Private errors fold into latents.

1. For each w let S₀(w) = {a : β(a,w) = 0} and S₁(w) its complement. W is independent of A, so each a lies in S₀(W) with probability exactly 1/2, and E|S₀| = 3/2.
2. Zero error, almost every w. If B = 0 then C = 0 is constant, so D must read A from u alone. So for almost every u, the labels α(u,·) that lie in S₀(w) are all equal. Every pair in S₀(w) is *row-separated*: the two labels never share a row. If B = 1 then C must read A from v alone, so every pair in S₁(w) is *column-separated*.
3. **Some pair is separated both ways.** Suppose not. Let R and L be the disjoint sets of row- and column-separated pairs of {0,1,2}. Since E|S₀| = E|S₁| = 3/2, some w has |S₀| ≥ 2 and some w has |S₁| ≥ 2, so R and L are both nonempty and no S has size 3 (three pairs in one set would empty the other). One of R, L is a single pair.
   - If R = {xy} and L ⊆ {xz, yz} contains xz: |S₀| = 2 forces S₀ = {x,y}, so z ∈ S₁. |S₀| = 1 forces S₁ to be a pair in L, so again z ∈ S₁. Then z ∈ S₁ always, contradicting probability 1/2.
   - If L is the single pair, the same argument with the roles swapped puts z in S₀ always.
4. So some x ≠ y never share a row or a column. Let I_x, I_y be their row sets and J_x, J_y their column sets, with I_x ∩ I_y = ∅ and J_x ∩ J_y = ∅. With p = P(U ∈ I_x), q = P(V ∈ J_x): P(A=x) ≤ pq and P(A=y) ≤ (1−p)(1−q).
5. Then 1/9 ≤ p(1−p)·q(1−q) ≤ 1/16, a contradiction. ∎

For general weights π on A the same steps give the condition √π_x + √π_y ≤ 1 for some x ≠ y.

## Claim 2: the support of P* is realizable in every panel, and the bound is sharp
- SAT: the six-event support is realizable in each of (a)–(g).
- Explicit (g) model for π = (1/4,1/4,1/2): U,V,W fair bits. A = u if u = v, else 2. If w = 0, B = 1 exactly when A = 2. If w = 1, B = 0 exactly when A = 2. C and D then know A. Checked in exact fractions.

## Numerics (`scripts/fit/gsqrt.py`, `gsqrt.out`)
Best total variation over 24 starts per k:

| π | min pair sum of √π | (g), k = 2, 3, 4, 6 | sat |
|---|---|---|---|
| (0.2, 0.3, 0.5) | 0.995 (inside) | ≤ 5e-10 | 6e-11 |
| (1/4, 1/4, 1/2) | 1 (boundary) | 1.0e-4, slow; exact model above | 6e-11 |
| (0.3, 0.3, 0.4) | 1.095 (outside) | 0.1000 | 6e-11 |
| uniform | 1.155 (outside) | 0.1308 | 6e-11 |

The earlier IV-3 mistake (Failure #10) was an EM floor with no argument behind it. Here the exclusion rests on Claim 1, and EM is only a consistency check on both sides of the threshold.

## Claim 3: (g) is saturated when |A| = 2, for all finite |B|, |C|, |D| (hand argument)
Let p₀, p₁ be the laws of B given A = 0, 1. Choose a coupling (b₀,b₁) of them with b₀ = b₁ on at most one value b*. This exists: only one b can have p₀(b)+p₁(b) > 1, and removing that excess leaves marginals that couple off the diagonal. W draws (b₀,b₁).
- If b₀ ≠ b₁, then B and W determine A, so C and D draw (C,D) from P(c,d | a,b) with shared randomness in W.
- If b₀ = b₁ = b*, run the three-node construction for P(a)P(c,d | a,b*): V draws the C value, U draws a table c ↦ (a,d), and A is read from the table.
A must not depend on W. It does not: A is always the table entry, with marginal P(a). ∎
So |A| = 2 laws can never separate sat from (g). At |A| = 2 every obstruction to (e) or (f) is automatically in M(g).

## Consequence for Conjecture 3, Interpretation B
P* is in M(sat) and not in M(g), M(f) or M(e). Therefore:
- **If (g) is support-saturated at every cardinality, Interpretation B is false for the pair (sat, g).** This is weaker than the (e) support saturation used by C11 and C12, because S(e) ⊆ S(f) ⊆ S(g).
- If (e) is support-saturated, (sat,e), (sat,f) and (sat,g) all fail at once.
- The law half of the refutation no longer needs C15 or an inflation LP.
- Track I-B of SP-70819420 (all-cardinality probabilistic saturation of (g)), and the "all 8 pairs close positively" outcome, cannot happen.

## Evidence on S(g) = all supports
- 3,000 of 3,000 structured supports (|A| 3–5, |B| 2–3, 5–9 events, per-b kernels chosen to need A at C or at D) are (g)-realizable (`scripts/fit/hunt_g.py`). Together with S(e) ⊆ S(g), the earlier 410 and 254 (e)-positive cases count too.
- 5,000 of 5,000 further supports in the still-open regime below (2–4 multi-b labels mixed with single-b labels, 8–13 events, 2,006 of them with at least 11) are (g)-realizable (`scripts/fit/hunt_g2.py`).
- **Partial construction 1: every label a has at least two b values.** Fix a label z. U and V range over the other labels, and A = u if u = v, else z. For a target event, W picks b values with r(z) different from r(y) for all y ≠ z. Then B and W tell C and D whether A = z, and otherwise both know A. (For the target (y,b), choose r(z) ≠ b first, then r(y′) ≠ r(z) for the rest.) Every event is reached.
- **Partial construction 2: every label a has exactly one b value.** V is a vector (c_b)_b. U is a value β and a table c ↦ (a,d) over the events with B = β. A = table[c_β].
- **Partial construction 3: exactly one label m has several b values.** Same columns. Row m puts m wherever every c_b (b ∈ B_m) is allowed for m, and otherwise a label with single value b at an offending c_b, which D recognizes because m cannot have that c.
- **Partial construction 4 (contains 2; any number of multi-b labels).** Write N_b for the labels whose only b value is b, and C(X,b) for the c values that X uses at b. *Hypothesis:* every c used by a multi-b label at b is also used by some label in N_b.
  - V is a vector (c_b)_b with c_b in C(N_b). C always outputs c_b, for every W.
  - Row of type (b, table): put table[c_b], a label of N_b.
  - Row of a multi-b label x: put x where c_b is in C(x,b) for every b that x uses. Otherwise pick a b with c_b not in C(x,b) and put a label of N_b that allows c_b.
  - In row x at a given b, D sees c. If c is in C(x,b) the label is x, otherwise it is the N_b filler. So D always knows A, and W may choose any b value for each label independently.
  - Replay: 4,000 of 4,000 random instances with 0–4 multi-b labels give the exact support (`scripts/fit/g_construct.py`).
- **Open case, now narrower:** at least two multi-b labels, some single-b label, and some multi-b label using a c value at b that no label in N_b uses (including N_b empty). For those columns, the filler in the other multi-b rows has to be a multi-b label, and W must then split the b values as in construction 1. Merging constructions 1 and 4 is the remaining step.

## Shortcut (2026-12-21, L-7afd2029): replace "saturated" by a smaller graph G₀, so C17 is not needed for the refutation
Conjecture 3 quantifies over any two pDAGs on the same visible variables. Let **G₀** have arrows B→C, B→D, C→D and one latent {A,C,D}. A and B are independent in G₀.
- **P\* ∈ M(G₀).** Let the latent be A. B is a coin. C and D read A and B.
- **S(G₀) ⊆ S(g) at every cardinality.** In a G₀ support every label a meets every value b that occurs.
  - *Two or more b values.* Fix a label z. U and V are copies of (event, bit). A = a(u) if u = v, else z. For the target event, W picks b values r(z) ≠ r, and all other labels get r. B and W tell C and D whether A = z, and otherwise u and v each determine A.
  - *One b value.* V is an event and supplies c. Row u is an event e, with the table c ↦ e if c = c(e), otherwise a fixed event with that c. A and D read the table.
  - Replay: 20,000 of 20,000 random G₀ supports are reproduced exactly (`scripts/fit/g0.py`).
- With P\* ∉ M(g), **the ordered pair (G₀, g) violates Interpretation B.** C17 (all supports) is still of interest for the pair (saturated, g), but the refutation no longer depends on it.

**Shorter proof that P\* ∉ M(g).** For labels x ≠ y: if they share a row, no w sends both to B = 0. If they share a column, no w sends both to B = 1. If they share neither, the product bound (1/9 ≤ 1/16) fails, so every pair shares a row or a column. Each label is sent to 0 with probability 1/2, so P(both 0) = P(both 1) for each pair. One of these is zero, hence both are. So the three labels almost surely get pairwise different values of a binary B, which is impossible. ∎
