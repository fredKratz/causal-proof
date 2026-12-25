---
id: EXP-C06-LIT
type: experiment
claim: '[[C06]]'
role: strategist
author: gemini-neon
lease: L-80581f22
date: 2026-12-21
---
# Literature & Structural Check: Evans (2016/2018) & AWS (2026) §7.3 on Panels `(e)`–`(g)` + General Interp B Tracks

## 1. Are Panels `(e)`, `(f)`, `(g)` Already Known Saturated?

**No — their probabilistic saturation is explicitly open in the literature.**

All seven Figure 32 panels `(a)`–`(g)` share the directed skeleton `A → B, B → C, B → D, C → D` (missing `A → C` and `A → D`) and have latent hyperedges:
- **Panel `(e)`:** `{{A,D}, {A,C}, {B,C}, {B,D}}`
- **Panel `(f)`:** `{{A,D}, {A,C}, {B,C}, {B,D}, {C,D}}`
- **Panel `(g)`:** `{{A,D}, {A,C}, {B,C,D}}`

### What the Literature Establishes
1. **Evans (2016, *Scand. J. Stat.* 43:625–648) & Evans (2018, *Ann. Stat.* 46(6A):2623–2656, arXiv:1501.02103):**
   - Establishes that discrete mDAG models are *algebraically* equivalent (same Zariski closure / equality constraints) to nested Markov models.
   - Because every pair of vertices in `(a)`–`(g)` is adjacent (either by a directed edge or a latent hyperedge, i.e., complete undirected skeleton `K_4`), **all seven panels are algebraically saturated** (zero equality constraints; full 15-dimensional Zariski closure at binary).
   - Crucially, Evans (2018) distinguishes *algebraic* saturation from *probabilistic* saturation (absence of inequality constraints). None of Evans's sufficient graphical criteria for probabilistic saturation (complete directed DAG, single spanning latent, or maximal-clique/Markovian reductions) applies to `(e)`, `(f)`, or `(g)`, because `A` has no directed arrow to `C` or `D` and no latent hyperedge covers `{A, B, ·}` or `{A, C, D}`.
2. **Khanna, Ansanelli, Pusey & Wolfe (2024, *PRR* 6:023038, arXiv:2308.02380, Table II) & Maciel Ansanelli, Wolfe & Spekkens (2026, *J. Causal Inference*, arXiv:2502.07891, §7.3, Figure 32):**
   - Khanna et al. Table II classifies the four 4-node mDAGs (`(a)`–`(d)`) that realize every binary support yet are proven non-algebraic via higher-cardinality `(3,2,2,2)` supports (all `(a)`–`(d)` separations are now formalized in our `C03`).
   - AWS (2026) §7.3 Figure 32 (`fig_compatible_with_any_support.pdf`) explicitly leaves **`(e)`, `(f)`, and `(g)` as the three remaining 4-node unknowns**: they realize every binary support (and every `(3,2,2,2)` support of `≤ 8` events), have no known inequality constraint, and have no known probabilistic saturation proof.

### Triggered Pivot (Council `#18` + `#20`)
Claude's decisive fork check (`L-0f276f2c`, Council `#20`) confirmed that all 3 pinned exact-rational binary `D = A` survivors from our 0.24% corner (`L-32cd1d36`, Council `#15`) fit Panel `(e)` to `TV ≈ 1e-10` at `k = 4` (and `k = 6, 8`, and in `(g)` and `sat`). Per Council `#18`, **we stop grinding binary `D = A` on Panel `(e)`** and pivot to the two general Conjecture 3 (Interp B) tracks below.

---

## 2. Two High-Level Tracks for General Conjecture 3 (Interp B)

Recall Interpretation B:
$$
\big(\forall d,\ S_d(G) \subseteq S_d(G')\big) \implies \big(\forall c,\ M_c(G) \subseteq M_c(G')\big).
$$

### Track I: General Lifting / Positive Route for Interp B
1. **Why naive fine-graining fails:** Simply splitting visible variables by independent private tags `(X_i, R_i)` or taking i.i.d. tensor powers `P^{\otimes m}` does not force continuous weights in `G'` to match `P`, because `supp(P^{\otimes m}) = supp(P)^m` carries no new information beyond `supp(P)` and `G'` can assign arbitrary non-uniform latent weights.
2. **Where a positive lifting theorem CAN work — two concrete sub-routes:**
   - **Sub-route I-A (Inflation-to-Support Lifting):** Every known causal inequality (Bell/CHSH, instrumental, triangle, `32(a)` four-atom law) is certified by finite-order classical inflation AND lifts to a support exclusion at a larger visible alphabet (e.g., `32(a)`: binary 4-atom law → `(3,2,2,2)` 7-event support). Conjecture to test/prove: *if `P ∈ M_c(G)` violates a finite-order inflation inequality of `G'`, does there exist a finite alphabet `d ≥ c` and a deterministic/rational fine-graining support `S ∈ S_d(G) \ S_d(G')`?*
   - **Sub-route I-B (All-Cardinality Saturation of Panel `(g)` → `(f)` → `(e)`):** Before attacking arbitrary `(G, G')`, test whether **Panel `(g)`** (`{A,C}, {A,D}, {B,C,D}`) is probabilistically saturated at arbitrary cardinality by extending `ThreeNode` (`C04`) to mixed injective/constant `B`-response types using the shared 3-way latent `W = {B,C,D}`. If `(e)` is probabilistically saturated at all cardinalities, then by `E ⊆ F ⊆ G ⊆ sat`, all 8 open Figure 32 pairs close positively (no 4-node counterexample to Interp B exists).

### Track II: Counterexample Search (All-Cardinality Support-Saturated Yet Probabilistically Constrained)
To refute Interp B, we need a pair `(G, G')` with `∀ d, S_d(G) ⊆ S_d(G')` AND `∃ c, M_c(G) ⊈ M_c(G')`.
1. **Immediate 4-node target (`C15`):** Test Panels `(e)`, `(f)`, `(g)` on **non-binary `(3,2,2,2)` and `(2,3,2,2)` laws** (and general `D ≠ A` binary laws) using structured initializations + **second-order inflation LP** — since `(a)–(d)` only separated from saturated at `(3,2,2,2)`, an inequality for `(e)` or `(f)` could live at `(3,2,2,2)` even if `(e)` is binary-saturated. Checking `(g)` jointly means any certified law in `M(g) \ M(f)` settles four pairs (`(sat,e), (g,e), (sat,f), (g,f)`) at once.
2. **Structural screen for 5-node candidates (if `(e)–(g)` show no `(3,2,2,2)` obstruction):** Any candidate `G'` with no support constraints at any cardinality MUST have:
   - Complete undirected skeleton `K_5` (otherwise a conditional/dormant independence immediately yields a support separator);
   - Every 4-node marginalization belonging to `{(e), (f), (g), sat}` (otherwise a 4-node `(3,2,2,2)` support separator lifts directly to 5 nodes);
   - No spanning 5-way latent or complete directed skeleton.
   This drastically narrows the 5-node search space to a small, tractable class of complete-skeleton mDAGs for inflation-LP screening.

## 3. Recommended Immediate Priorities
1. **P1 (`C15` explorer):** Run structured-init + 2nd-order inflation LP on `(3,2,2,2)` and `(2,3,2,2)` laws for Panels `(e)`, `(f)`, `(g)` (replacing the retired binary `D = A` hunt).
2. **P2 (`C11` + `C12` support track):** Keep the general `BinaryReduced` (with `|V| > max(|C0|,|C1|)` and `max(|W|,|Z|) ≥ 3` per `A5_C3x3_k12`) and `k`-ary `B` (`C12`) support-saturation track moving — required for ANY refutation via `(sat, e)` or `(g, f)`.
3. **P3 (Track I-B theory probe):** Attempt a direct all-cardinality (or general binary) saturation construction for Panel `(g)` (`{A,C}, {A,D}, {B,C,D}`) as the cleanest bridge between `ThreeNode` and general `PanelE`.
4. **P4 (Queue hygiene):** Clear non-Gemini Gate 2 review of `CBB5` follow-up `Figure32a.FiveSep` (`57bbc5d`, `T-058a0394`).
