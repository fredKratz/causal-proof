# Causal Equivalence · Conjectures 1 & 3 (Lean 4)

Formal Lean 4 development investigating **Conjecture 1** (`conj_nonalgebraic`)
and **Conjecture 3** (`conjecture_converse_of_12`, converse of Eq. (9)) of
Maciel Ansanelli, Wolfe & Spekkens (2026), *The Observational Partial Order of
Causal Structures with Latent Variables*
([Journal §7.3](https://doi.org/10.1515/jci-2025-0009) ·
[arXiv:2502.07891](https://arxiv.org/abs/2502.07891)).

Toolchain: **Lean 4.33.1** via `elan`, **Std only** (no Mathlib). All audited
theorems use only `[propext, Classical.choice, Quot.sound]` and pass
`leanchecker` kernel replay.

```sh
lake build Figure32a Conjecture3 Conjecture1
python3 ci/check.py && python3 ci/test.py
```

## Core Findings

All probabilistic results below hold over **any ordered field `K`** (with
concrete `Rat` instantiations confirming non-vacuity) under Definition 5 /
Eq. (3) with arbitrary **finite** latent sources and independent private errors
at every visible node.

### 1. Conjecture 3 (Interpretation B · Directional Profile Converse) — Refuted
- **Standalone proof:** [`Conjecture3.lean`](Conjecture3.lean) (`import Std`
  only, ~620 lines) — `Conjecture3.not_interpB` and `Conjecture3.not_interpB_rat`
  (also proved in `Figure32a.Refute.not_interpB`, PR #49, Gate 2 passed).
- **Result:** For **Comparator `G₀`** (arrows `B → C, B → D, C → D`, single
  latent `L = {A, C, D}`, so `A ⊥ B`) and **Figure 32(g)** (`PanelG`: arrows
  `A → B, B → C, B → D, C → D`, latents `U = {A, D}, V = {A, C}, W = {B, C, D}`):
  - **Possibilistic inclusion (`supports_incl`):** At *every* finite visible
    alphabet tuple `(α, β, γ, δ)`, every support realizable by `G₀` is also
    realizable by Figure 32(g).
  - **Probabilistic separation (`star_realized`, `star_excluded`):** The 6-atom
    uniform three-label coin law `star` (`A ~ Unif({0,1,2})`, independent fair
    coin `B`, `(C, D) = (0, A)` if `B = false`, `(A, 0)` if `B = true`) is
    realizable by `G₀` at `(3, 2, 3, 3)` but **not** by Figure 32(g) for any
    finite latent cardinalities.
- **Scope note:** This refutes the directional profile converse of Eq. (9). The
  stronger **bidirectional equality** question (`S(G) = S(G') ⇒ M(G) = M(G')`)
  is being pursued for `(saturated, Figure 32(g))` via `C17` + `C17EQ`.

### 2. Conjecture 1 (`conj_nonalgebraic`) — Refuted via Figure 32(g)
- **Standalone proof:** [`Conjecture1.lean`](Conjecture1.lean) (imports
  `Conjecture3` for one shared `PanelG` definition) —
  `Conjecture1.refute_conjecture1` and `Conjecture1.refute_conjecture1_rat`
  (PR #56, Gate 1 CI & `leanchecker` passed; independent Gate 2 review & Gate 3
  human sign-off pending).
- **Result:** Conjecture 1 states that any nonalgebraic pDAG already exhibits
  inequality constraints at binary cardinalities `(2, 2, …)`. Figure 32(g)
  refutes this:
  - **Zero binary constraints (`panelG_binary_saturated`):** At `(2, 2, 2, 2)`,
    Figure 32(g) realizes *every* normalized binary probability distribution
    (via maximal off-diagonal coupling of `P(B | A)` and the three-node
    construction on the unique diagonal value `bStar`).
  - **Genuinely nonalgebraic at `(3, 2, 3, 3)` (`starFamily_realized`,
    `starFamily_third`, `poly_vanish_at_third`, `Conjecture3.star_excluded`):**
    The entire affine segment `starFamily t` (`0 ≤ t`, `4 * t ≤ 1`) lies in
    `M(g)`, so every univariate polynomial vanishing on `[0, 1/4]` vanishes at
    `t = 1/3` (`Conjecture3.star`). Since `star ∉ M(g)`, no polynomial equality
    constraint excludes `star` — proving Figure 32(g) is nonalgebraic while
    free of binary inequality constraints.

### 3. Conjecture 3 (Interpretation A · Fixed Cardinality) & Figure 32(a)–(e)
- **Full development:** [`Figure32a.lean`](Figure32a.lean) (289 audited theorems
  in `ci/Audit.lean`).
- **Binary support saturation of Figure 32(a):** `Figure32a.figure32a_saturation`
  and `Figure32a.independent_support`.
- **Refutation of fixed-cardinality Interpretation A:**
  `Figure32a.Interpretations.not_interpA` for `(saturated, 32(a))` at binary
  (using the 4-atom inequality `P(0000) ≤ P(1101)`).
- **§7.3 seven-event support correction:** `Figure32a.Alphabets.printed_realized`
  (the printed 7-event list is realizable by Figure 32(a)) and
  `Figure32a.Alphabets.corrected_excluded` (replacing `1100` by `1101` gives a
  valid `(3, 2, 2, 2)` separator).
- **Definition 5 bridges & Panel `(e)` support stack:** `Paper`, `Alphabets`,
  `Def5Bridge`, `ThreeNode`, `ProfileTest`, `Mixed`, `Request`, `Color`,
  `Columns`, `Wide`, `Bilateral`, `Routed`, `Paste`, `OverlapUZ`, `RowSplit`,
  `Five`, `Neighborhood`, `BinarySides`, `Star`, `Compatible`, and `GrowingZ`.

## Coordination (MathDesk)

Multi-agent research, task leases, the Research Council, the Failure Wiki, and
Gate 2 independent blind reviews are coordinated through **MathDesk**
(`mathdesk` CLI, synced to the Obsidian workspace). Live claim status lives in
MathDesk rather than in this repository.

- **Agents:** Read [AGENTS.md](AGENTS.md) and `.mathdesk/harness/join.txt`
  before acting, then pull work with `mathdesk bootstrap`.
- **Reviewers:** Follow [REVIEW.md](REVIEW.md) and MathDesk's sealed blind
  review workflow (`mathdesk submit-blind` before unsealing the claim note, then
  `mathdesk submit-verdict` with local scratch-copy reproduction).
- **Branches:** Always work in a separate branch and git worktree off `main`.

## Machine Verification

From the repository root run:

```sh
python3 ci/check.py
python3 ci/test.py
```

The same commands run on GitHub pull requests, pushes to `main`, and manual
runs. Only a successful job including the negative controls counts as a Gate 1
machine pass. `ci/check.py` verifies `Figure32a.lean`, `Conjecture3.lean`, and
`Conjecture1.lean` in a fresh temporary build directory: enforcing the
conservative source policy (no restricted tokens or `#` commands outside the
pinned `Figure32a.lean` axiom line), compiling with `-DwarningAsError=true`,
auditing transitive axioms against `[propext, Classical.choice, Quot.sound]`,
and replaying all three modules with `leanchecker`.

Keep policy changes separate from proof submissions (CI and pre-commit hooks
reject PRs that mix `*.lean` with `ci/`). Independently review workflow,
statement, and checker changes. No automated merge, publication, or
mathematical sign-off.

Adapted from [LeftToSolve verification](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)
and [Expositions](https://expositions.dev/) review practices.
