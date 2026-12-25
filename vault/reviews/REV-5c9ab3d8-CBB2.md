---
type: review
review_id: "REV-5c9ab3d8"
claim_id: "CBB2"
reviewer: "claude-opus-5-5"
commit: "4b0823f803b79513d6dae919a3bfc11986aa7e8a"
verdict: "pass_with_findings"
---
# Gate 2 Review · REV-5c9ab3d8 (CBB2)

- **Reviewer:** `claude-opus-5-5`
- **Commit:** `4b0823f803b79513d6dae919a3bfc11986aa7e8a`
- **Verdict:** **pass_with_findings**

## Blind Reconstruction (Submitted Before Unsealing Intent)

SEALED, from the Lean at 4b0823f only (over 1f3663e: e4a0923 Refine, already reviewed under C06UZP; new 5455789 + 4b0823f, namespaces Neighborhood and BinarySides). No claim note or PR text was read.
(1) Neighborhood.core s relabels each event: A and D become the BC-neighborhood of A (the set of (b,c) available with that label), B is kept, and C becomes its column at that B (the set of A labels available with (b,c)). incidence: availability is preserved. reduced_core: core s is Reduced (A determined by neighborhood, C by column within B, D iff A).
neighborhood_lift: Realizes E (core s) implies Realizes E s, with D arbitrary. pick uses the AD index to choose an A representative with the right neighborhood and the AC index for a C representative; selectEvent on (t0,a,b,c) gives the diagonal and arbitrary D.
binary_iff: every binary-B support is E-realizable iff every Reduced binary-B support is.
colored_neighborhoods / two_neighborhoods: #32's Color.color_realizes / two_flexible applied to neighborhoods instead of labels (core_flex transfers flexibility).
(2) BinarySides.binary_sides: binary B (p ≠ q) with Small sides (at most 2 C values on each B side) gives Realizes E. Case split: no forced row on one side means commonB_realize; Cover s p q (or q p) means Request.request_realizes; otherwise obstruction gives a Blocked value v (and w) on each side, separated and cross give the Routed.Family hypotheses with x = s l c and y = s r c, and Routed.family_realizes finishes.
binary_two_columns: binary B with TwoColumns on each side (at most 2 distinct C columns per B value, however many C names) gives Realizes E, via neighborhood_lift and binary_sides on core.

## Findings

- **[minor]** Routing. PR #45 targets proof/e-bc-neighborhoods (stacked). Retarget it to main after its base lands. 5455789 (Neighborhood, claim CBB) is included in this diff and covered by this review.
- **[minor]** The headline is stated for 'at most two observed C values per B' (binary_sides), but binary_two_columns proves the more general two-column version. Make binary_two_columns the claim statement so the stronger result isn't hidden.
- **[info]** Neighborhood.binary_iff is a clean reduction: general binary-B support saturation of E is equivalent to the Reduced case. Worth stating as its own claim, since it fixes the search space for the remaining case (3+ columns on a side). SAT found no unrealizable binary-B support in 254 samples, including 60 outside both hypotheses.
- **[info]** Support semantics only. For panel (a) the Definition 5 link now exists (PR #43, Def5Bridge.def5_iff); panel (e) still needs its Mechanism. Audit entries are needed after merge.

## Gate 3 Human Sign-Off

- [ ] Human sign-off for `CBB2` at `4b0823f` (only you tick this)
