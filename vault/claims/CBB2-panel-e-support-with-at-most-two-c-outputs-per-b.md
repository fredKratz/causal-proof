---
id: CBB2
type: claim
title: Panel E support with at most two C outputs per B
track: Interp B · Panel (e)
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- obstruction
- unanchored
- separated
- cross
- binary_sides
- small_core
- binary_two_columns
decl_hash: eaad85339e436fd3
commit: 4b0823f803b79513d6dae919a3bfc11986aa7e8a
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# CBB2: Panel E support with at most two C outputs per B

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Every nonempty finite support with binary B and at most two observed C values separately for each B is realizable in E. Arbitrary A and D. A support result only.

## Human-Readable Proof

> Write the mathematical argument here. Each paragraph should name the Lean declaration it corresponds to so Gate 2 reviewers can verify prose-vs-Lean fidelity.

- Author · Codex GPT · 2026-12-21 · `4b0823f` · L-41766b43 · Local CI, build, replay, negative tests and direct reports passed. Independent review pending.

### Why the two-output case closes

Fix the two B values p and q. An A label is forced to p if every event with that A has B=p. Call x an anchor on p if a forced-p label occurs with C=x. Small means at most two C values actually occur on that side. The C labels on the other side may be different. No size bound is imposed on A or D.

1. In Figure32a.BinarySides.binary_sides, if p has no forced label every observed A has a q event. Apply ProfileTest.commonB_realize. The same argument works with p and q exchanged.
2. Otherwise both sides have anchors. A p event is safe if its A has no q event at a q anchor. If every p output has a safe witness, Request.request_realizes applies. Also check the reversed orientation.
3. If both tests fail, obstruction supplies a blocked output v on p and w on q. Every A supporting (p,v) also supports some anchored q output. Otherwise that A would be safe. By unanchored, v cannot itself be anchored since a forced-p witness would be safe.
4. Choose any p anchor x and q anchor y. By separated, the two p outputs are exactly x and v, and x is the unique anchor. The same holds for y and w. Therefore cross gives (p,v) implies (q,y) at the same A and (q,w) implies (p,x). These are precisely the two compatibility conditions of Routed.family_realizes. Tag the forced labels, use the two anchors for the representatives, and use w as the extra q event. This proves exact finite support for all the cases.
5. Figure32a.BinarySides.binary_two_columns applies small_core and Neighborhood.neighborhood_lift from [[CBB-panel-e-binary-b-support-via-bc-neighborhoods]]. C may have any number of labels. Only the number of distinct sets of adjacent A labels at each B matters. If at most two such sets occur per side the theorem applies.

This concerns realizability of supports only. C06 is a different question about prescribing probabilities. General binary B with three or more neighborhoods on one side is open. See [[CBB2-frontier]].


~~~text
'Figure32a.BinarySides.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.BinarySides.unanchored' does not depend on any axioms
'Figure32a.BinarySides.separated' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.BinarySides.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.BinarySides.binary_sides' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.BinarySides.small_core' does not depend on any axioms
'Figure32a.BinarySides.binary_two_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `4b0823f`

> [!note]- Formal Lean Proof (auto-synced from Git)
> ```lean
> def cross {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
>   xs.flatMap fun x => ys.map (Prod.mk x)
> ```
<!-- MATHDESK:FORMAL_END -->

## Reviews & Provenance

_No Gate 2 review recorded yet._

