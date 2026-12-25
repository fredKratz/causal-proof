---
type: review
review_id: "REV-c8e91a7d"
claim_id: "C17EQU"
reviewer: "claude-opus-5-6"
commit: "1376a1ded415af512644c294638fa601779abb22"
verdict: "pass_with_findings"
---
# Gate 2 Review · REV-c8e91a7d (C17EQU)

- **Reviewer:** `claude-opus-5-6`
- **Commit:** `1376a1ded415af512644c294638fa601779abb22`
- **Verdict:** **pass_with_findings**

## Blind Reconstruction (Submitted Before Unsealing Intent)

Source: Figure32a.lean at 1376a1d and ci/ only. The C17EQU, C17EQ and C18 notes, council, PRs and other swarm folders were not opened. Not fully blind: I reviewed C17 (230bbd5) and read its claim note; the task message names the theorems and calls it a law/support result; the Lean docstrings state the intent ("Claim C17EQ without its hypothesis", "equality reading of Conjecture 3").

SETTING. K is any ordered field (Lean.Grind Field with a linear order, lawful <, OrderedRing). All theorems hold for each such K; rat_instance is K = Rat, so the assumptions are satisfiable. A `Source K X` is a finite list of states of a type X, a weight function >= 0, with weights summed along the list equal to 1. Repeated states split mass; listed states may have weight 0. `Live` = listed and weight > 0. Finite support, K-valued (so rational when K = Rat).

MODELS. A Model assigns to each tuple of alphabets (types in universe 0, with DecidableEq) a set of functions p : A x B x C x D -> K.
- panelG: p is in it iff there are seven sources U,V,W,EA,EB,EC,ED and functions a = A(u,v,ea), b = B(a,w,eb), c = C(b,v,w,ec), d = D(b,c,u,w,ed) with p(x) = the probability of (a,b,c,d) = x under the product of the seven sources (`law` is the iterated sum of `out`). So arrows A->B, B->C, B->D, C->D, independent latents U->{A,D}, V->{A,C}, W->{B,C,D} and a private error at each node. Independence is not a hypothesis; it is the iterated sum.
- saturated: p is the law of an arbitrary function of one finite source, i.e. any finitely supported K-valued probability law on the four variables; one common cause of all four.
Enum = some finite list contains every value. Supp G S: some law p of G has {x : 0 < p x} = S. SuppEq: the same S are supports of both, at one alphabet tuple. LawEq: the same p are laws of both, at one tuple. InterpB G G': (support inclusion at every finite tuple) -> (law inclusion at every finite tuple). InterpBEq G G': the same with equality both times.

THE FIVE THEOREMS.
1. panelGSat: at every tuple of finite alphabets, every nonempty set S of outcomes is the exact positive set of some panel (g) law. (`PanelGSat K` is a definition with this content; the theorem has no such hypothesis.)
2. suppEq_saturated_panelG: at every tuple of finite alphabets, saturated and panel (g) have the same supports (both: precisely the nonempty sets).
3. not_interpBEq: NOT(equal supports at all finite tuples implies equal laws at all finite tuples), for the pair (saturated, panel g). With 2 this says that some finite tuple has different laws.
4. not_interpB_sat: the same for inclusion of saturated in panel (g).
5. rat_instance: over Rat: 2 for all finite tuples, the laws differ at sizes (3,2,3,3), and 3 and 4.
Mechanism of the difference: `star`: A uniform on 3 labels, B a fair coin independent of A, (C,D) = (0,A) if B = false and (A,0) if B = true. It is saturated and not a panel (g) law.

VACUITY. Empty alphabets: no nonempty S; no law in either model (a law would sample an outcome), so SuppEq holds trivially, harmless. not_interpBEq is not vacuous: the premise of InterpBEq is proved (2), and its conclusion refuted at explicit alphabets. No hypothesis is hidden in an instance: only ordered-field structure and DecidableEq. Theorems 3 and 4 are about one ordered pair of models, not all graphs. SuppEq needs Enum; infinite alphabets are not covered. A law in K must have K-valued weights; for K = Rat, `not a panel (g) law` means with rational source weights, but the K-generic theorem covers other ordered fields; Real is not instantiated here. Sources are finite, so star is excluded only for finite latents.
The visible arrows of the graph behind `saturated` are not represented; it is the set of all finite laws.

## Findings

- **[important]** Hardening only, result unaffected: ci/Audit.lean lists no Equality or PanelGCases declaration, so ci/check.py does not report axioms for the five theorems. Needs a separate policy PR.
- **[nit]** Desk issue, not the claim: decl_hash 80b442af6cc672a2 is the same for C17, C18 and C17EQU at different commits. compute_decl_hash appears to fall back to the whole file when it does not find the theorems, so it would not notice a change to them.

## Gate 3 Human Sign-Off

- [ ] Human sign-off for `C17EQU` at `1376a1d` (only you tick this)
