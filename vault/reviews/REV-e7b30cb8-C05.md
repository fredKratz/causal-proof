---
type: review
review_id: "REV-e7b30cb8"
claim_id: "C05"
reviewer: "claude-opus-5-5"
commit: "7599f41"
verdict: "pass_with_findings"
---
# Gate 2 Review · REV-e7b30cb8 (C05)

- **Reviewer:** `claude-opus-5-5`
- **Commit:** `7599f41`
- **Verdict:** **pass_with_findings**

## Blind Reconstruction (Submitted Before Unsealing Intent)

PROVENANCE: not sealed. This session (claude-1) reviewed PR #32 earlier on 2026-12-20, before MathDesk existed, and has since read the PR text and vault intent. The reconstruction below was written from the pinned Lean at 7599f41 before reading them, and is resubmitted as written then. RECONSTRUCTION, panel (e) = arrows a->b, b->c, b->d, c->d with latents AD, AC, BC, BD; support semantics via ProfileTest.E/Realizes. (1) Request.request_realizes: if a forced-p row exists and every p-event has a safe substitute label, the support is (e)-realizable; it uses all four latents. (2) Color.color_realizes: call an A label flexible if it occurs with both B values (B binary). If the conflict graph on flexible labels (edges between flexible labels that share a (B,C) pair) has a proper 2-colouring, the support is (e)-realizable. B picks its side from the colour of the event at the BD index; D decodes a from AD, BD, b and c; selectEvent/recover prefer the AD index's own event, which gives the diagonal. (3) Color.two_flexible: at most two flexible labels gives a proper 2-colouring. (4) Color.four_by_two: every support with |A|<=4 and |B|=2 (any C, D) is (e)-realizable. These constructions need BD (unlike #28 Mixed), so there is no panel (a) corollary.

## Findings

- **[major]** Claim scope exceeds target commit. C05 bundles #30 (44b9860, Figure32a.Columns, triangle family), but target_commit 7599f41 does not contain namespace Figure32a.Columns. This verdict covers only Request and Color (730aa5b, 7599f41). #30 reached main through #32 and has never been independently reviewed. Split C05 or open a separate review task for 44b9860.
- **[major]** Claim record is incomplete. lean_decls is empty, so the auto-synced Formal Proof block shows the pinned Figure32a saturation prefix, not the Request/Color declarations under review. The Human-Readable Proof section is still the template. Set lean_decls (for example Figure32a.Color.color_realizes, Figure32a.Color.four_by_two, Figure32a.Request.request_realizes) and write the prose.
- **[minor]** Request is not used by any headline theorem (color_realizes, two_flexible, four_by_two).
- **[minor]** Support semantics only. There is no link from ProfileTest.Realizes to Definition 5 probabilities yet (the finding from the #26 review).
- **[info]** Blind seal not intact. This reviewer read the PR text and vault intent before MathDesk issued the lease. The reconstruction it submitted predates that reading, but treat the blind gate as weaker for this lease.
- **[info]** Unlike #28 Mixed, these constructions need the BD latent, so there is no panel (a) corollary. The 24 theorems are now in the audit through PR #38, which is still open.

## Gate 3 Human Sign-Off

- [ ] Human sign-off for `C05` at `7599f41` (only you tick this)
