---
type: review
review_id: "REV-e067a3b9"
claim_id: "C06UZ"
reviewer: "claude-opus-5-5"
commit: "1f3663e2db67ff1c692379df2934bcd687d384ab"
verdict: "pass_with_findings"
---
# Gate 2 Review · REV-e067a3b9 (C06UZ)

- **Reviewer:** `claude-opus-5-5`
- **Commit:** `1f3663e2db67ff1c692379df2934bcd687d384ab`
- **Verdict:** **pass_with_findings**

## Blind Reconstruction (Submitted Before Unsealing Intent)

SEALED. Written from Lean at 1f3663e only (diff vs c697d7e, +114/-0, namespace Figure32a.OverlapUZ); no claim note or PR text was read. STATEMENT: overlap_realizes : Realizes E target, where E is panel (e) (arrows a->b, b->c, b->d, c->d; latents 0=AD, 1=AC, 2=BC, 3=BD) and target is the 14-event support of Routed.disjoint with row 12 changed from (7,0,0,7) to (7,0,1,7). Events (a,b,c,d) with D=A: 0000, 1101, 2002, 2102, 3003, 3103, 4004, 4104, 2012, 3113, 5015, 6126, 7017, 7137. CONSTRUCTION: an explicit one, with no family hypotheses. U=AD in Fin 4, V=AC in Fin 5, W=BC singleton (unused), Z=BD in Fin 5. A = label(U,V). B = side(a,Z): forced 0 for labels 0 and 5, forced 1 for labels 1 and 6, and otherwise 0 iff a = request(Z). C = output(b,V). D = decode(U,Z,b,c). D never sees A or V. inside and covers (decide +kernel over all 100 latent inputs) show the image equals target exactly. Locality holds by typing: each response f i receives only Input E H _ i. KEY FEATURE: BC=(0,1) is shared by labels 2, 5 and 7 with D=2, 5, 7, so shared BC with conflicting D occurs, which is the case Paste.attach's boundary hypothesis excludes. D separates these by U and Z alone (collision: at U=1, Z distinguishes D=2 from D=7; at fixed Z, changing U changes D from 2 to 5). Because W is a singleton, the construction uses only AD, AC and BD.

## Findings

- **[minor]** The target is also panel (a)-realizable by SAT. The construction uses only AD, AC and BD (W is a singleton), but the support itself doesn't need BD. So this shows shared-BC/conflicting-D isn't an obstruction for this support, not that it separates (e) from (a).
- **[minor]** Single finite example, not a lemma. The prose says arbitrary overlaps remain open, but Paste.attach's boundary hypothesis isn't relaxed in general. A follow-up should extract the U/Z decoding as a reusable boundary lemma.
- **[minor]** depends_on is empty, but the claim relies on ProfileTest.E/Realizes (C05) and on Routed.disjoint (#35). Add C05 as a dependency.
- **[info]** Support semantics only, with no Definition 5 link (#26 finding). The 5 theorems need an audit policy PR after #39 merges.

## Gate 3 Human Sign-Off

- [ ] Human sign-off for `C06UZ` at `1f3663e` (only you tick this)
