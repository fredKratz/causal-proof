---
type: review
review_id: "REV-e373c1fc"
claim_id: "C03"
reviewer: "claude-opus-5-5"
commit: "19c5cd7d1a3c52e2c47a5b5db670ab8330b70f3b"
verdict: "pass_with_findings"
---
# Gate 2 Review · REV-e373c1fc (C03)

- **Reviewer:** `claude-opus-5-5`
- **Commit:** `19c5cd7d1a3c52e2c47a5b5db670ab8330b70f3b`
- **Verdict:** **pass_with_findings**

## Blind Reconstruction (Submitted Before Unsealing Intent)

SEALED, from the Lean at 19c5cd7 only (+321/-0 over c86ff4b, the current tip of main; namespace SeparatorsBCD). No claim note or Council text about this commit was read.
It defines PanelB (latents AD, AC, BC, CD) and PanelD (AD, AC, BD, CD) as functional models with arrows a→b→c→d and b→d, plus reaches4. Both match the panel table in tools/support_sat.py. Transfer.PanelC (AD, AC, BD) comes from main.
Part 1: eventsDC, 8 events over (A,B,C,D) in (3,2,2,2). dc_panelD_exact: an explicit PanelD with latents (Bool, T, Bool, Bool) has image exactly eventsDC (decide +kernel). dc_panelC_impossible: no PanelC with ARBITRARY latent types has image exactly eventsDC. The proof is a hand chase through the per-A rules (dc_zero, one, two_rules): it shows column v1 is constantly 1 and column v0 is constantly 0, forces b(0,w1) = b(2,w1) = true, and gets a D clash at (u2, v0/v2, w1). separation_dc packages both: S(d) is not contained in S(c) at (3,2,2,2).
Part 2: eventsCB, 8 events. witnessC (PanelC) and witnessD_cb (the same tables, CD latent trivial) realize it exactly. cb_panelB_impossible: no PanelB with arbitrary latents realizes it (row u1 is constantly 1, u2 never gives 1, a b-value clash at w2'/w0). separation_cb and separation_db: S(c) ⊄ S(b) and S(d) ⊄ S(b).
My SAT replay agrees: DC is realizable in a, b, d, e, f, g but not c; CB in c, d, e, f, g but not a or b.

## Findings

- **[minor]** Routing. 19c5cd7 is on no origin branch and no PR exists. It needs a push of proof/panel-bcd-separators and a PR to main, which then needs a non-Gemini GitHub-side check and an audit policy PR.
- **[minor]** Claim placement. These are new support separations S(d) ⊄ S(c), S(c) ⊄ S(b) and S(d) ⊄ S(b) at (3,2,2,2), filed under C03, whose Statement is the (saturated, 32a) corrected separator. Give them their own claim, or extend C03's Statement, so Gate 3 signs off on what was actually proved.
- **[minor]** Model semantics. The results are stated for functional PanelB/PanelC/PanelD images, not Definition 5 mechanisms. The C10 bridge covers only panels (a) and (e). Before using them as InterpB vacuity results (as interpB_pair does for (sat, 32a)), add Definition 5 lifts or a support_iff for panels b, c, d.
- **[info]** Bonus from SAT: eventsCB is also not (a)-realizable, so it separates (c,a) and (d,a) too. That is consistent with existing results; no new claim needed.

## Gate 3 Human Sign-Off

- [ ] Human sign-off for `C03` at `19c5cd7` (only you tick this)
