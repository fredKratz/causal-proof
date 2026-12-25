---
type: review
review_id: "REV-3ffb2010"
claim_id: "C11STAR"
reviewer: "claude-opus-5-5"
commit: "21884bfabd66fa5b6953751a95eb4a759e594aae"
verdict: "pass_with_findings"
---
# Gate 2 Review · REV-3ffb2010 (C11STAR)

- **Reviewer:** `claude-opus-5-5`
- **Commit:** `21884bfabd66fa5b6953751a95eb4a759e594aae`
- **Verdict:** **pass_with_findings**

## Blind Reconstruction (Submitted Before Unsealing Intent)

From Figure32a.lean at 21884bf only (parent 190cf79, +117/-0, one new namespace Star). Star support over a label type I: for every i two events, (A,B,C,D) = (i,false,c0,i) and (i,true,tip i,i). Fits says that response functions label:U->V->I, side:I->W->Z->Bool, emit:Bool->V->W->C and readD:U->Z->Bool->C->I (the panel (e) incidence AD=U, AC=V, BC=W, BD=Z) always output a star event with D equal to the label, and reach every (i,b). lower: if tip is injective and Fits holds, then I injects into W or I injects into Z. No finiteness is assumed. Proof: if every row of label is constant, then for a w reaching (i,true) the value emit true v w equals tip i for every v, so w determines i. Otherwise some row u has two labels. A z giving side false for one of them forces side true at that z for the other label in the row, so every column of label is constant, and z then determines i through readD u z false c0. upper: with at least two labels, C=I and tip=id, there is a fit with U and W trivial and V=Z=I, so the bound is attained on the Z side. realizes: any fit whose events are exactly those of a list s gives Realizes E s through RowSplit.realizes. Consequence: no fixed bound on both |W| and |Z| works for all binary-B supports. Not claimed: that Realizes E for the star support yields a Fits with the same W and Z; an explicit W-side attaining model; any law statement; general binary-B saturation (C11).

## Findings

- **[low]** lower is about Fits tables. No theorem says that a Realizes E model of the star support yields a Fits with the same W and Z, so the bound for panel (e) models rests on a prose step (it looks routine). Say so, or add the converse.
- **[low]** Only the Z side is attained in Lean. SAT finds a model with |Z|=1 and |W|=n at n=3 and 4, so the W side is also sharp there; worth a line in the note.
- **[low]** Branch proof/c11-row-boundary is not on origin and has no PR; the Star theorems need a separate audit policy PR.
- **[info]** The dichotomy in lower also bears on laws. It suggests that a star law with A uniform on 3 or more labels and B an independent fair coin is outside M(e), which matches the square-root law in experiments/C06-panel-g-sqrt-constraint.md (hand argument, not reviewed). Reviewer interest: that note is mine.

## Gate 3 Human Sign-Off

- [ ] Human sign-off for `C11STAR` at `21884bf` (only you tick this)
