---
type: review
review_id: "REV-d728dd0c"
claim_id: "CBB5"
reviewer: "claude-opus-5-5"
commit: "57bbc5dd598b9c60e7b60eec13670c42c18ec7cf"
verdict: "pass_with_findings"
---
# Gate 2 Review · REV-d728dd0c (CBB5)

- **Reviewer:** `claude-opus-5-5`
- **Commit:** `57bbc5dd598b9c60e7b60eec13670c42c18ec7cf`
- **Verdict:** **pass_with_findings**

## Blind Reconstruction (Submitted Before Unsealing Intent)

Reconstructed only from Figure32a.lean at 57bbc5d (parent 190cf79, +376/-0, one new namespace FiveSep). Objects: pat2 is a list of 10 events over Nat-valued (A,B,C,D) with D equal to A: (0,0,0),(1,1,0),(2,0,1),(2,1,0),(3,0,0),(3,0,2),(3,1,0),(4,0,0),(4,0,1),(4,1,1) as (A,B,C). This is Five.pattern 2 with the visible D set to A. Realizes G s means: there are latent alphabets (any Type 0, finite or not), independent coordinates on their full product grid, and local deterministic responses, whose set of outputs is exactly the image of s. E has visible arrows A->B, B->C, B->D, C->D and latents AD, AC, BC, BD. A32 is the same arrows with latents AD, AC, BC only. Theorem pat2_separates_E_A32: Realizes E pat2 AND NOT Realizes A32 pat2. In words: one explicit support with cardinalities (5,2,3,5) lies in S(e) and not in S(a), so the support class of panel (e) is strictly not contained in that of panel (a). Positive half: apply Five.five_realizes at i=2, then transport from the dependent visible alphabet to constant Nat by ofTest/relabel/toTest. Negative half: Realizes implies Test, a retraction r from latent index triples of events to events; writing g(u,v,w) for AD=u, AC=v, BC=w, locality gives A from (u,v); B from (A,w); C from (B,v,w); D=A from (B,C,u). A finite hand case analysis pins rows u=3 and u=4 and leaves no value for A(3,1). Not claimed: anything about patterns 0,1,3,4; panels b,c,d,f,g; laws or M-classes; Conjecture 3 itself; smaller alphabets; minimality; the general statement CBB5 that all binary-B five-label supports are in S(e).

## Findings

- **[low]** The claim Statement and lean_decls still cover only five_realizes. The separation pat2_separates_E_A32 is a different result (S(e) not contained in S(a)) and should be its own claim or be added to the Statement and lean_decls.
- **[low]** Branch proof/cbb5-pat2-not-a32 is not on origin and has no PR, so GitHub CI has not run on it. The FiveSep theorems are not in ci/Audit.lean; add them in a separate policy PR.
- **[info]** Scope. The theorem settles one support against panel (a) only. It makes the premise of Conjecture 3 false for the ordered pair (e),(a); it says nothing about law classes or the open pairs. SAT (lead, not proof) says the same support is also outside S(b), S(c) and S(d), while patterns 0, 1, 3 and 4 with D=A are inside S(a) and S(b).
- **[info]** Provenance. The reviewer reported the SAT lead for this separation in REV-671462f1. The Lean proof was written independently by Gemini and the reviewer contributed no code.

## Gate 3 Human Sign-Off

- [ ] Human sign-off for `CBB5` at `57bbc5d` (only you tick this)
