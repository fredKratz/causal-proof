# Review V

## 0. Written before reading the proof

To prove: for each finite nonempty T build ONE finite label table A(row,col), and finitely many plans.
A plan is a pair of response maps: B(label) -> b and C(b,col) -> c. C cannot see the row or the label, only (b,col).
So for a fixed plan and column, all rows whose label in that column goes to the same b receive the same c. That c must
be accepted by every such label (LEGAL). Within a row, (b,c) must determine the label (DECODES). Each triple of T must
actually happen (COVERS). A is independent of the plan; that is the whole difficulty.

What would make a construction fail:
- a column holds in different rows labels a1,a2 which a plan sends to the same b, with no c common to both (LEGAL);
- a row holds labels a1,a2 in different columns, sent to the same b with the same c (DECODES);
- a label with only one b-value cannot be moved, so all plans must live with its placements;
- if T_a is a subset of T_a' at b, the c of a is never evidence against a', so separation needs a' to give something else;
- a label b-side used by a plan must exist (B(a) must be a b-value of a): a "home" may not exist for some labels;
- a triple (a,b,c) that needs a non-default b for a, or a c that collides with the filler of the row, may not be covered.

## 1. Verdict

CORRECT after small stated repairs of wording. I found no error in the construction and no counterexample. One sentence of the
DECODES argument is false as literally written in one case (G1), but that case contains no filler, so the conclusion stands.
Sections 1-5 were written after reading the proof; section 0 before.
Reviewer: claude-opus-5-6, session claude-1-review-v, same model family as other Claude agents here. Hand review, not a Lean proof, not a sign-off.

## 2. Gaps and unclear places (none fatal)

G1. "In a column of d free at b, b is not tight." False for a column X_g with t0=d private: X_g fixes nothing, even at tight sides.
  Repair: t0 is private only if P_h is empty; |P_h| is largest, so then every P_b is empty, there are no forced labels and no fillers,
  every Com_b(d) is empty and nothing is tight. Add: "(X_g has private t0 only when there are no public values, hence no phi.)"
G2. Rule 2, "or the row is R(u,t)". Here t must be the COLUMN's value (as in rule 3). If it is read as "any row of type R", the condition is
  vacuous, since only R and F rows have phi. Both readings are valid: the extra cells hold f_b(k) in columns fixing vec_b=k. Both tested.
  Repair: say "the row is R(u,t) with this same t".
G3. "for each non-tight b and k in Com_b(d)": must say b != h. (h is never tight, as d is in S_h(y) but not in P_h.) Taken literally with b=h
  it would only add harmless duplicate columns, because the output at h is t anyway. Also h is excluded by "fixes some sides b != h".
G4. "any holder" in rule 5 must be ONE choice per row and d, not per cell. The text says "the row's stand-in y(d)", so this is stated, but the
  DECODES step at h depends on it.
G5. "every holder accepts k at b, so k is in Com_b(d)" also uses k in P_b (true, phi has k in P_b). "Some holder has S_b not inside
  Com_b(d)": not tight and Com nonempty gives a holder y with S_b(y) != Com_b(d); always Com_b(d) is a subset of S_b(y), hence strict.
G6. Outputs not named by the rules (nobody at that side) are arbitrary; should be said. In the default plan there is no m, b0, k0.
G7. In R(u,p) with u rejecting several vec_b, one is picked. Fine, one filler only; all that matters is that column K_p then does not show u.

## 3. Steps, with the justification found

| Step | Justification | Result |
| --- | --- | --- |
| h exists | some P_b nonempty: P_h nonempty. All empty: no forced labels, T nonempty, so a flexible label exists | ok |
| h side used only by some labels | labels not using h are N (flexible) or forced elsewhere; both have own rows | ok |
| f_b(k) defined | k in P_b means some forced label at b accepts k | ok |
| injections, al_b | max of P_h gives them; injective makes al_b single-valued; every k in P_b is al_b(p) for some p | ok |
| t0 exists | P_h nonempty, or h used by a flexible u and S_h(u) is nonempty and private | ok |
| columns nonempty | P_h nonempty gives E_p; else D nonempty and nothing tight gives (empty v,d) | ok |
| Com_b(d) | holders of d never empty; if some holder does not use b, Com is empty; so nonempty Com or tight means all holders use b | ok |
| choices v exist | Com nonempty at tight sides | ok |
| one value of B only | no flexible labels, no b != h; F0, extra rows, columns E_p, default plan suffice | ok |
| no flexible / no forced labels | H,N,D empty and only F-type rows / no phi, F0 shows stand-ins | ok |
| y(d) defined | holders nonempty; "not accepting (b,k)" includes not using b | ok |
| rules in order, R(u,p), column p | K_p with phi: f_b(k). Otherwise u. K_p without phi: u accepts vec at all its sides | ok |
| same row, other public p' | f_h(p'), at h, even if vec_b=k. Never u unless it is that label, impossible (u flexible) | ok |
| same row, private d | f_b(k) if vec_b=k, else y(d); y(d) may be u, covered | ok |
| X_g outside row R(g) | nothing fixed so rule 2 is off; u, f_h(t0) or y(t0) | ok |
| plans exist | g in N uses two sides, neither h, so one is not b0; m in N: b0 != h automatic | ok |
| LEGAL at h | labels there are u with t in S_h(u), f_h(t), y(d); f_b(k) has b != h; N never at h | ok |
| LEGAL fixed side | f_b(k): vec_b=k. u in K_p: accepted, by absence of phi. y(d) and u in column d: vec_b in Com_b(d), all holders accept. N only in X_g, nothing fixed | ok |
| LEGAL free side | no f_b; everything else of H at h; m gets k0 or a value of S_b0(m); g gets own value; g != m avoids b0, so one output never serves both | ok |
| DECODES at h, row R(u,t) | columns of value t show u or f_b(k) (not at h); others f_h(t') or y(d) fixed per row | ok |
| DECODES at h, R(g), F, F0 | value t determines f_h(t) or y(t); g and f_b(k) are not at h | ok |
| DECODES at h, extra rows of F0 | only cells with value k change, all of them, to f'. f_h(k)=f_h(k') causes no problem as c differs | ok |
| DECODES off h, who can be there | N only in row R(g), one cell; f_b(k) one label per row; m only at b0. In R(g), g and m in H differ in side | ok |
| m in N moved | m appears only in cell (R(m),X_m); that row has no phi; no H label is moved | ok |
| m=u rejects k | outputs received by m are legal, so never k | ok |
| m a stand-in, b0 fixed | t private, so vec_b=k would have triggered rule 2; m emits vec_b != k | ok |
| m a stand-in, b0 free | clause 1 failed, so all holders accept k, k in Com; non-tight so clause 2 has a holder and m is one; m emits outside Com | ok, with G1, G5 |
| extra rows of F(b,k) | f_b(k) occurs only in rule 2 cells, all emitting k; f' forced at b and accepts k | ok |
| COVERS (u,h,t) | default plan, R(u,t), E_t (vec empty) or (v,t): shows u at h, emits t | ok |
| COVERS (u,b,k), u has public p | R(u,p), E_p shows u, b free, t public: emits k0=k | ok |
| COVERS (u,b,k), u only private | row R(u,d) has no phi. k in Com: tight, some v has v_b=k; non-tight, column v+[b:k]. k not in Com: b not tight, (v,d) free, emits k0 | ok |
| COVERS (g,b,k) | R(g), X_g, m=g, k0=k | ok |
| COVERS forced | b != h: F(b,k), K_p with al_b(p)=k. h: F0, E_p. f' != f_b(k): extra row, same cell | ok |
| SIZE | row and plan counts asserted in the code on every instance | ok |

Two different labels at one non-home side in one row can only be m and f_b(k), at b0; excluded above.

## 4. Tests (own code: rv_check.py from the statement, rv_build.py from the text, rv_run.py, rv_extra.py)

Free choices random: h among ties, injections, f_b(k), phi, t0, stand-ins, positions of N, free outputs; unspecified outputs are an illegal junk value.
- Exhaustive over label families as multisets of nonempty accept-sets (one random set of choices each), all complete, 0 failures:
  |B|=1,|C|=3, 1-3 labels (119); 2x2, 1-4 labels (3,875); 2x3, 1-3 labels (45,759); 3x2, 1-3 labels (45,759). Total 95,512.
- Random, up to 5 b-values, 4 c-values, 7 labels: 134,481, 0 failures. Counts with N nonempty 21,901; no public value 18,112;
  private t0 4,786; some tight side 2,669; nonempty Com but not tight 5,260; stand-in clauses 1/2/3 used 29,759/9,346/4,624.
- Random near-equal labels, up to 5 b-values: 78,141 with rule 2 as in G2, and 70,627 with the wider reading; 0 failures.

Deliberate changes (same random generator); every one is caught:

| Change | failing / tried | condition broken |
| --- | --- | --- |
| home not the side with most public values (map then cannot be injective; I dropped values) | 4484/5465 | COVERS |
| non-injective map P_b to P_h | 1131/10327 | COVERS |
| tight sides left free | 342/17729 | DECODES |
| all sides with nonempty Com fixed, tight or not | 260/20977 | COVERS |
| no columns v+[b:k] | 288/22156 | COVERS |
| no filler in rows R(u,p) | 2447/20434 | LEGAL |
| stand-in clause 1 ignored | 392/22019 | DECODES |
| stand-in clause 2 ignored | 75/23729 | DECODES |
| rule 2 off in private columns | 1571/27891 | DECODES |
| N labels allowed at b0 | 2646/32793 | LEGAL, DECODES |
| m always emits k0 | 1192/30692 | DECODES |

These show the checker finds all three kinds of error, and that each hypothesis is needed by THIS construction. They do not show that another
construction must fail (in particular the two "home/injection" rows reflect how I truncated the map).

## 5. Not checked

- The match between the puzzle statement and the original causal claim (C17), or the Lean definitions. I reviewed only the statement I was given.
- thmV.py, BRIEF.md and the "idea that was missing before" remarks; not opened, not needed.
- Exhaustive tests used one random choice of the free options per support, not all choices. No exhaustive test for |B|>3 or more than 4 labels.
- No formal verification.
