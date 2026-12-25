# Independent comparison (written before opening any author opinion)

Lean 1376a1d against arXiv:2502.07891v3, HTML version.

- Paper Conjecture 3 is worded as: M-law of G not of G' implies support of G not of G'; "the converse of Eq. (9)". Eq. (9) is about non-inclusion of whole profiles. Contrapositive is Lean InterpB, with G first. No restriction on the pDAGs.
- Section 8 restates it at one cardinality tuple, with equality. Section 7.3 also counts a fixed-tuple mismatch at (2,2,2,2) as a refutation.
- The pair (saturated, panel g) refutes each of these, given the Lean theorems.
- Def. 5: finite variables by assumption (Sec. 2.1, footnote 5), Eq. (3) finite sums, one error per node. Lean matches. The exclusion proof also carries over to arbitrary probability spaces.
- Figure 7.2(g): a->b, b->c, b->d, c->d; facets {a,c}, {a,d}, {b,c,d}. Matches PanelG.
- Real probabilities: Lean is generic in ordered fields, and only Rat is instantiated.

---

# Review: do the Lean theorems refute Conjecture 3?

Reviewer: Claude Opus 5.6, session claude-1-review-eq, fresh subagent, not an author. 2026-12-24.
Lean: `1376a1d`, Figure32a.lean (branch proof/c17eq-bridge). Paper: arXiv:2502.07891v3 (9 Sep 2026), HTML.
Method: reading only. I did not compile Lean. The section above was saved before I opened the claim notes. One line of
the desk bootstrap output (a prior intent saying the hypothesis was discharged) was visible before that.

## Verdict

Yes, subject to the Lean file compiling and a check of the long support proof. The pair G = saturated, G' = Figure 7.2(g)
refutes Conjecture 3 as printed. I found no mismatch in the definitions that weakens this.

| Reading | Verdict | Lean |
| --- | --- | --- |
| R1. As printed: converse of Eq. (9), inclusion, whole profiles | Refuted | `not_interpB_sat` (also `Refute.not_interpB`) |
| R2. Equality of whole profiles | Refuted | `not_interpBEq` |
| R3. Equality at one cardinality tuple (Sec. 8 wording) | Refuted at (3,2,3,3) | `suppEq_saturated_panelG` with `saturated_law_ne_panelG`; no single named theorem |
| R4. Inclusion at one tuple (`InterpA`) | Refuted at (3,2,3,3) | same two theorems; `not_interpA` is about Figure 7.2(a), which I did not review |
| R5. All four visible variables binary | Not addressed by this pair | none |

R5 is not Conjecture 3. It is the route Section 7.3 suggests for finding a counterexample.

## The six checks

1. **Model class (Def. 5).** Section 2.1 assumes every variable is discrete and finite, and footnote 5 cites Ref. [16]
   for finite latents being no loss when visible variables are finite. Eq. (3) is a finite-style sum over latents and errors.
   "Arbitrary cardinality" means any size. So finite sources are the paper's own class, not a weaker one.
   There is one independent error per node, and Lean has the same. Lean has no theorem for infinite sources.
   The exclusion does not need finiteness. My argument for arbitrary probability spaces: fold errors into U, V, W.
   - Since W is independent of (U,V), P(b(x,W)=0) = 1/2 for each label x.
   - Suppose labels x, y share a row with positive probability (one u, two draws of v). By Fubini, almost no w gives both b=0:
     then c=0 for both, and d reads the same (0,0,u,w) but must equal both x and y.
   - Suppose they share a column with positive probability. Then almost no w gives both b=1, because c reads the same (1,v,w).
   - If neither has positive probability, x and y lie in complementary boxes up to measure zero. So 1/3 <= pq and
     1/3 <= (1-p)(1-q), which is impossible.
   - So each pair has P(both 0)=0 or P(both 1)=0. With marginals 1/2 the two b values differ almost surely. Three binary
     values cannot differ pairwise.
   The support direction builds finite models, so it carries over to any larger class.
2. **Figure 7.2(g).** The figure is an SVG. I viewed it and tested which node centres lie inside each red loop with the
   browser's point-in-fill test. Loops in (g): {a,d}, {a,c}, {b,c,d}. Arrows, read by eye and from the path coordinates:
   a->b, b->c, b->d, c->d. By Def. 13 each loop is one latent. `PanelG.out` matches exactly.
3. **Saturated.** The paper calls a structure saturated if it realizes every distribution. The Lean model is the pDAG with one
   latent parent of a, b, c, d and no arrows, with private errors absorbed into the latent. It is in the class and
   consistent with the same nodal ordering as (g). That it realizes every law is immediate, but Lean states it only for supports.
4. **Conjecture 3.** It says: a law of G not of G' implies a support of G not of G', "the converse of Eq. (9)".
   Eq. (9) and Def. 7 quantify over all cardinality vectors. The contrapositive is `InterpB G G'`, with the same order of
   G and G'. The direction is right. Section 8 restates it with equality at a certain tuple. `InterpBEq` is the
   profile version of that; it is a consequence of the conjecture, so refuting it is at least as strong.
5. **(3,2,3,3) and real numbers.** Def. 7 fails at one tuple, and Section 2.2 says one tuple is enough for inequivalence.
   Lean proves the theorems for every ordered field in its sense. That covers the reals mathematically, but the file
   instantiates only `Rat` and imports only Std. The rational instance alone would not exclude real-parameter models; the
   generic theorem, or the argument in check 1, does.
6. **Restrictions.** None found: no faithfulness, no latent-free condition, no exception. Visible cardinalities are finite.
   Section 7.3 lists (g) as undecided against the saturated class, so this pair is in the paper's intended scope.

Partial check by hand: with a(0,0)=0, a(0,1)=1, a(1,0)=2, a(1,1)=0 (arguments u,v) and W choosing (b(0),b(1),b(2)) from
(1,0,0) and (0,1,1), panel (g) realizes exactly the six-event support of `star`. So support and law really do part here.

## Definitions

| Lean | Paper | Result |
| --- | --- | --- |
| `Source` | finite variable with P(E), Sec. 2.1 | Match. Zero weights and repeated states are harmless |
| `PanelG`, `out`, `law` | canonical pDAG of Fig. 7.2(g), Eq. (3) | Match. Latents are sources directly, not f(E) |
| `Comparator` | pDAG b->c, b->d, c->d, latent {a,c,d} | Valid pDAG; not in Fig. 7.2 |
| `saturated` | one latent parent of all four | Match; errors absorbed |
| `Model`, `Enum` | M(G, c) indexed by cardinalities | Match. Types replace numbers; empty types are harmless |
| `Supp` | Def. 20 and S(G, c) | Match |
| `SuppIncl`, `LawIncl` | element-wise inclusion at one tuple | Match |
| `InterpB` | Conjecture 3 as printed | Match (contrapositive) |
| `InterpBEq` | equality form over all tuples | Consequence of the conjecture, not its wording |
| `SuppEq` and `LawEq` at one tuple | Section 8 wording | Match |
| `InterpA` | inclusion at one tuple | Not the printed wording; close to Sec. 7.3 |
| field `K` | probabilities in [0,1] | Match for the reals by instantiation, not done in Lean |

## Gaps

High
- None in the definitions.

Medium
- The support half rests on `every_support` (about 450 lines). I read its statement and how it is used, not its proof.
- At 1376a1d, `ci/Audit.lean` lists no `Equality` theorem and not `every_finite_support`. I found no sorry, axiom or
  native_decide in the source, but I have no axiom report or build result of my own.

Low
- The figure is 7.2(g) in v3, both HTML and PDF. "Figure 32" will not lead a reader to it.
- Conjecture 3 is numbered only in v3. The v1 and v2 HTML pose it as an open question. Cite v3.
- No named theorem for the one-tuple readings, for real numbers, or for infinite sources.
- `not_interpB` alone does not refute the equality readings: in the comparator a and b are independent, so its supports are
  a strict subset. The saturated pair is the one to cite.

## Claim notes (read afterwards)

- **C17EQ** claims too little in its limits: it still calls the result conditional on C17, which 1376a1d removes. It also
  claims too much in its header: status gate2_pass, while the note says no Gate 2 review is recorded, `lean_decls` is empty, and the
  commit is the conditional 29a455f. It does not mention that Section 8's one-tuple wording is refuted too.
- **C18** is accurate. Its two open questions have answers in the paper: the profile reading is the printed one, and any
  pDAG on the same visible nodes is allowed. Its remark that finiteness is not needed is right. Its statement that
  (saturated, g) is unsettled is out of date.

## Sentence I think can be defended publicly

"Conjecture 3 of arXiv:2502.07891v3 is false: the saturated structure and the mDAG of Figure 7.2(g) realize the same supports
at every choice of finite visible cardinalities, but at cardinalities (3,2,3,3) there is a distribution that Figure 7.2(g) cannot
realize."

Add "machine-checked in Lean 4" only with a clean build and axiom report for the named theorems. Do not say that anything
is shown for binary variables, or that (e) and (f) have the same supports as the saturated class. (e) and (f) are
not saturated either, since (g) structurally dominates them (Lemma 3), but that step is not in these theorems.

## Not verified

- Compilation, axioms, and the proof body of `every_support`.
- Ref. [16]'s finiteness theorem at source. I relied on the paper's citation and on the argument in check 1.
- Any journal version, or later work that already settles the conjecture.
