# Causal Equivalence · Conjecture 3 (Lean 4)

Formal Lean 4 development investigating Conjecture 3 of Maciel Ansanelli, Wolfe &
Spekkens (2026), *The Observational Partial Order of Causal Structures with
Latent Variables* ([Journal §7.3](https://doi.org/10.1515/jci-2025-0009) ·
[arXiv:2502.07891](https://arxiv.org/abs/2502.07891)): does possibilistic
inclusion/equivalence imply probabilistic inclusion/equivalence?

Toolchain: **Lean 4.33.1** via `elan`, **Std only** (no Mathlib).

```sh
lake build                     # build Figure32a
lake env lean Figure32a.lean   # fresh elaboration with axiom report
```

## Main results in `Figure32a.lean`

- **Binary support saturation of Figure 32(a):** `Figure32a.figure32a_saturation`
  and `Figure32a.independent_support`.
- **Refutation of Interpretation A (fixed cardinalities):**
  `Figure32a.Interpretations.not_interpA` for `(saturated, 32(a))` at binary.
- **Refutation of Interpretation B (all-cardinality directional profile, converse
  of Eq. (9)):** `Figure32a.Refute.not_interpB` for `(comparator G₀, panel (g))`
  over arbitrary ordered fields with finite latent sources.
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

## Machine verification

From the repository root run:

```sh
python3 ci/check.py
python3 ci/test.py
```

The same commands run on GitHub pull requests, pushes to `main`, and manual
runs. Only a successful job including the negative controls counts as a Gate 1
machine pass. `ci/check.py` prints JSON with the source SHA-256; `rejected`
means source policy failed and `inconclusive` means a build, audit, replay, or
setup step failed (both exit nonzero).

The checker compares the pinned prefix of `Figure32a.lean` through
`BinarySaturation` against `ci/statement.txt` (from `6027ade`), compiles from
scratch with warnings treated as errors, checks the target type, audits
transitive axioms for every theorem listed in `ci/Audit.lean`, and runs
`leanchecker`. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.
The audit file is written into the build directory only after the proof has been
elaborated, and the checker requires one `"checked with"` line per listed
theorem. The conservative token filter includes comments and rejects every `#`
except the pinned `#print axioms figure32a_saturation`. Register any new Lean
files in `ci/check.py` and add newly merged theorems to `ci/Audit.lean` in a
separate policy PR.

Keep policy changes separate from proof submissions (CI rejects PRs that touch
both). Independently review workflow, statement, and checker changes. Use
isolated runners without secrets for untrusted code. No automated merge,
publication, or mathematical sign-off.

Adapted from [LeftToSolve verification](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)
and [Expositions](https://expositions.dev/) review practices.
