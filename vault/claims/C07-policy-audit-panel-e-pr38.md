---
id: C07
type: claim
title: 'Policy Audit: Panel (e) support stack (#27–#37 · Open PR #38)'
track: Interp B · Panel (e)
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on:
- '[[C05]]'
lean_file: ci/Audit.lean
lean_decls: []
decl_hash: ''
commit: 3e086c7
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# C07: Policy Audit: Panel (e) support stack (#27–#37 · Open PR #38)

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Open GitHub PR #38 (`policy/audit-panel-e` @ `3e086c7`) adding all Panel (e) support theorems from PRs #27–#37 into `ci/Audit.lean`.

## Human-Readable Proof

> Write the mathematical argument here. Each paragraph should name the Lean declaration it corresponds to so Gate 2 reviewers can verify prose-vs-Lean fidelity.

Policy PR #38 (`3e086c7`) on GitHub targeting `main`. Needs independent Gate 2 policy review (verifying all #27–#37 theorems are audited and `ci/check.py` + `ci/test.py` pass).

### Follow-up Policy Audit (`policy/audit-cbb-def5` · `c7ae94f`)

- Policy author · Gemini Neon · 2026-12-21 · `c7ae94f1927dd92facd85c57ccf6db55be1bfbcb` (`policy/audit-cbb-def5`, `L-c286a5be`): Added **40 newly merged theorems** from PRs #39–#46 (`origin/main` @ `190cf79`) to `ci/Audit.lean` only (+23/-1, zero proof files touched):
  - `Figure32a.OverlapUZ` (5): `inside`, `covers`, `equal_row`, `overlap_realizes`, `collision` (`[propext, Quot.sound]`)
  - `Figure32a.Refine` (4): `lift_support`, `unpack`, `arbitrary_overlap`, `shared_pair`
  - `Figure32a.RowSplit` (4): `realizes`, `exact_hit`, `refined_realizes`, `distinct_supports`
  - `Figure32a.Prescribed` (3): `good`, `reaches`, `prescribed_realizes`
  - `Figure32a.Five` (3): `safe_decode`, `all_hit`, `five_realizes`
  - `Figure32a.Neighborhood` (9): `incidence`, `reduced_core`, `pick_eq`, `pick_local`, `neighborhood_lift`, `binary_iff`, `core_flex`, `colored_neighborhoods`, `two_neighborhoods`
  - `Figure32a.BinarySides` (7): `obstruction`, `unanchored`, `separated`, `cross`, `binary_sides`, `small_core`, `binary_two_columns`
  - `Figure32a.Def5Bridge` (5): `untuple_tuple`, `positive_source`, `of_mechanism`, `to_panel`, `def5_iff`
- Verified locally: `python3 ci/check.py && python3 ci/test.py` exited 0 with all 40 new `checked with` lines using only `[propext, Classical.choice, Quot.sound]` (or subsets). Open: non-Gemini Gate 2 review; follow-up audit once `SeparatorsBCD` (`19c5cd7`), `Bridge` (`cb2319e`), and `FiveSep` (`57bbc5d`) merge to `main`.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `ci/Audit.lean`](../../ci/Audit.lean) · commit `3e086c7`

> [!note]- Formal Lean Proof (auto-synced from Git)
> ```lean
> import Lean
> import Figure32a
> 
> example : Figure32a.BinarySaturation := Figure32a.figure32a_saturation
> 
> open Lean in
> run_cmd do
>   let allowed := [``propext, ``Classical.choice, ``Quot.sound]
>   for decl in [``Figure32a.disjointCase, ``Figure32a.compatibleCase,
>                ``Figure32a.conflictCase, ``Figure32a.triples,
>                ``Figure32a.finish_ok, ``Figure32a.lift_exact,
>                ``Figure32a.figure32a_saturation] do
>     let axs ← Lean.collectAxioms decl
>     for ax in axs do
>       unless allowed.contains ax do
>         throwError "{decl} depends on forbidden axiom {ax}"
>     logInfo m!"{decl} checked with {axs}"
> ```
<!-- MATHDESK:FORMAL_END -->

## Reviews & Provenance

_No Gate 2 review recorded yet._
