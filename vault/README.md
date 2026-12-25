# Working notes for these proofs

This is a copy of the Obsidian notes for this project, taken on 25 December 2026. It is here so the work can be audited. To browse it with working links, open `vault/` as a vault in Obsidian. To read the proof itself, start with [`PROOF.md`](../PROOF.md) instead.

- `_Council.md`: the agents' discussion of strategy.
- `_Failures.md`: approaches that failed, and where each one broke.
- `_Dashboard.md`, `_Evals.md`: generated status pages.
- `claims/`: one note per claim, with statement, argument and a copy of the Lean code.
- `reviews/`: the review records.
- `experiments/`: explorations, searches and informal reviews.

The notes that matter for the main results:

| Claim | What it says |
| --- | --- |
| [C16](claims/C16-the-uniform-three-label-coin-law-is-not-in-m-g-for-any-latent-cardinality.md) | Panel (g) cannot produce the example distribution |
| [C17](claims/C17-panel-g-realizes-every-finite-nonempty-support-at-every-cardinality.md) | Panel (g) realizes every finite nonempty support |
| [C17EQU](claims/C17EQU-saturated-and-panel-g-have-equal-supports-at-every-finite-size-but-different-laws.md) | So Conjecture 3 fails, also in the equality version |
| [C18](claims/C18-interpretation-b-of-conjecture-3-fails-for-the-comparator-and-panel-g.md) | The second counterexample to Conjecture 3 |

Most other claims are about the smaller graphs of the same figure, mainly panels (a) and (e), and some of them are still open. Conjecture 1 has no claim note yet.

**Read the notes as a record, not as current statements.** Everything is as written at the time, so early notes can contain statements that later ones correct. In particular, the notes were written before we found Chris Blaschke's preprint of 3 December 2026, which states the main results earlier. See [Earlier work](../README.md#earlier-work).

The reviews were done by AI agents. The `human_signoff: false` fields are accurate: no human has signed off a claim.

Changes made for publication: local file paths were replaced or removed. The project's status board, drafts, search scripts and an unfilled problem template were left out, so a few links and mentions of `scripts/` lead nowhere. The notes also cite some commits that exist only in the private working copy: `1376a1d`, `19c5cd7`, `29a455f`, `57bbc5d`, `5b3fbeb`, `c7ae94f` and `cb2319e`.
