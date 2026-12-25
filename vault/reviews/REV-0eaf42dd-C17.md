---
type: review
review_id: "REV-0eaf42dd"
claim_id: "C17"
reviewer: "claude-opus-5-6"
commit: "230bbd5e929f0013f67e09e9be4fb2241286cb4d"
verdict: "pass_with_findings"
---
# Gate 2 Review · REV-0eaf42dd (C17)

- **Reviewer:** `claude-opus-5-6`
- **Commit:** `230bbd5e929f0013f67e09e9be4fb2241286cb4d`
- **Verdict:** **pass_with_findings**

## Blind Reconstruction (Submitted Before Unsealing Intent)

Source: only `Figure32a.lean` at 230bbd5 (and ci/). Vault, council, PR and swarm folder not opened.

OBJECTS. Node = {a,b,c,d}. `arrows i j` = "j is a parent of i": a has none; b<-a; c<-b; d<-b and d<-c (no arrow a->c, a->d). G32 has three latents, Fin 3. Latent 0 (U) is read by a and d; latent 1 (V) by a and c; latent 2 (W) by b, c AND d. An alphabet family X gives each node its own type X a, X b, X c, X d : Type (universe 0), with no finiteness or DecidableEq hypothesis. Assignment X = one value per node. Grid H = one value for each latent, from the FULL product H0 x H1 x H2.

Realizes G32 s, for s : Fin n -> Assignment X: there are latent ranges H_l : Type, a total map out : H0xH1xH2 -> Assignment X, and response functions f_i whose argument type contains only the latents node i reads and the values of its parents, such that
 (1) for every latent triple t and node i, out(t)_i = f_i(latents read by i at t, parent values of out(t));
 (2) out(t) is an event s e for every t;
 (3) every event s e is out(t) for some t.
As arrows is acyclic, (1) makes out the unique solution of the structural equations: A=f(U,V), B=g(A,W), C=h(B,V,W), D=k(B,C,U,W). So it says {out(t)} = {s e}, with every latent combination counted. The latents are thereby logically independent (full product). No probability occurs; putting any full-support product law on the finite latents is a separate, unstated step.

THEOREM 1, every_support: for all X : Node -> Type, all n, all s : Fin n -> Assignment X and any e : Fin n, Realizes G32 s. There are no other hypotheses.

THEOREM 2, every_finite_support: for all X, every predicate S on assignments that has the same members as some list l, and is nonempty, there are m and response functions with all three latents ranging over Fin m, with the equations (1) for all t and i, and for all x: (exists t, out t = x) iff S x. So: every nonempty finite set of (a,b,c,d) tuples is exactly the possible-outcome set of a deterministic structural model on graph G32 with three independent finite latents.

VACUITY AND STRENGTH.
- n = 0: no e : Fin 0, so Theorem 1 says nothing for the empty support. This is needed? Not for the bare predicate: with an empty latent range, out has empty domain and (1)-(3) hold provided functions f_i exist. The exclusion is the natural one (a probability has nonempty support); it excludes only the empty set.
- Empty alphabets: if some X i is empty, no assignment exists and the hypotheses fail; harmless.
- Repeated events in s (or in l) are allowed; only the image counts.
- Theorem 1 does not say the latent ranges are finite; Theorem 2 does (Fin m), and m >= 1 since S is nonempty.
- Infinite alphabets are allowed but the support must be finite. Infinite supports are not covered.
- X i : Type, not Type u. Not a real restriction for finite supports (relabel), but formally only universe 0.
- `open Classical` affects only the proof; the statements contain no decidability. No local notation, instance, or macro. `Realizes`, `Input`, `input`, `Grid`, `G32` resolve to Figure32a.ProfileTest (Paper.Realizes is a different thing and is not opened); to be confirmed by machine.
- Only the support is realized, not a given distribution.
- D reads W. If the intended graph had W read only by B and C, this would be weaker than intended. The pinned binary `Model` at the top of the file has D read only (b,c,u), so G32 is a different (larger) graph from that pinned one.

## Findings

- **[important]** Hardening only, result unaffected: ci/Audit.lean lists no PanelGCases declaration, so ci/check.py does not report axioms for C17. Needs a separate policy PR.
- **[nit]** pubRow in every_support picks the filler pair at any side with public values where u does not accept the value; the prose requires a side u uses. Both valid, difference not listed in the note.
- **[nit]** lean_decls uses the bare name every_support, which also matches Figure32a.Both.every_support. Use full names.
- **[nit]** The note speaks of positive probability; the Lean theorems are about the exact image of the latent product. The step to a full-support product law is not in these theorems.

## Gate 3 Human Sign-Off

- [ ] Human sign-off for `C17` at `230bbd5` (only you tick this)
