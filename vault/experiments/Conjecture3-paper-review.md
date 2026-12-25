# Conjecture 3 paper and reduced Lean file: independent review

- Agent review · 2026-12-24 · Reviewer: Claude Opus 5.6 (fresh subagent; wrote none of the reviewed work)
- Scope: `paper/Conjecture3-proof.pdf` (sha256 `ca295df4…170a02`) and `paper/Conjecture3Reduced.lean` (sha256 `b1a44dc0…e4cd5c`). Both are untracked, so the hashes identify them. Any change voids this review for the changed part.
- Same model family as the author may apply. No human sign-off is implied and no box was ticked.

## Verdict

- PDF: **correct**. No mathematical gap found.
- Lean file: **correct**. The final theorems say what the header and PDF claim, apart from the wording points below.
- REVIEW.md verdict: **Pass** (nits only).

## Findings (all nits; none is mathematical)

1. Lean header line 13, "(Figure 32(g) in earlier versions)", and the `PanelG` docstring "Figure 32". The arXiv HTML of v1, v2 and v3 all number it Figure 7.2. The number 32 may come from the PDF, which was not checked. Repair: confirm the source of "32", or say only "Figure 7.2(g)".
2. PDF Section 5 table, Corollary 2. The third sentence (failure at the single sizes (3,2,3,3)) has no named Lean theorem. It follows at once from `same_supports`, `star_in_saturated` and `star_excluded`; a scratch theorem `single_size` compiled with the three standard axioms. Repair: list those three names, or add the theorem.
3. PDF Section 5 table, Lemma 3. `panelG_every_support` is the panel (g) half of Theorem 1(a), not Lemma 3. The bridge is `table_test`, then `every_finite_support`, then the end of `panelG_every_support`. Repair: list `table_test, every_finite_support` for Lemma 3 and move `panelG_every_support` to Theorem 1(a).
4. Lean docstrings of `every_support` and `panelG_every_support` use internal names ("Theorem V, claim C17"). Repair: refer to Theorem 1(a) of the note.
5. Repository rule, not the proof: `ci/check.py` in this checkout (and on local `main`) accepts only `Figure32a.lean` and `ci/Audit.lean`, so it would reject `paper/Conjecture3Reduced.lean` (read from the source, not run). Repair: register the file in a separate policy PR before committing it.

## Part A: the PDF

Read line by line.

- Reduction (1): each absorbed error goes to a hidden cause that its node reads. Sound.
- Section 2, Steps 1 to 4: sound. Both cases of the 1/4 bound hold. Step 3 uses only values of positive probability.
- Infinite-variable remark: argument sound as sketched (Fubini; by-hand check only).
- Support remark: the example was computed; C and D are well defined and exactly the six outcomes occur.
- Lemma 3: D uses B, C, row and plan only, all allowed. Nonempty index sets follow from coverage and T nonempty.
- Section 4: all objects are well defined, including all P_b empty, t0, stand-ins and the exception in (4). Statement (3) holds for each column type with a private value. Legality, decoding and coverage cover every case.
- Corollary 2, including the equality and single-size sentences, follows.

Own implementation of Section 4, written from the PDF text only, with random choices wherever the text leaves one free. The author's `check.py` was not opened.

| Test | Runs | Failures |
| --- | --- | --- |
| All supports, labels x sides x values = 2x2x3, 2x3x2 (4 repeats each) | 32,760 | 0 |
| 3x2x2 (8 repeats) | 32,760 | 0 |
| 4x2x2 (3 repeats) | 196,605 | 0 |
| 3x3x2 (1 repeat) | 262,143 | 0 |
| Random, up to 6 labels, 5 sides, 4 values, 3 seeds, 55 s each | 1,345,113 | 0 |

Here a support means the set T of triples (A, B, C). Filler pairs, tight sides, all stand-in cases, the exception in (4) and private t0 all occurred. Each of six broken rules was detected (10 s each): arbitrary home side, arbitrary stand-in, no exception in (4), tight sides not fixed, no filler pair in R rows, guests not avoiding b0.

## Part B: the Lean file

- Compiles in 7 s with Lean 4.33.1 and `-DwarningAsError=true`. All six axiom reports: `propext`, `Classical.choice`, `Quot.sound`. `leanchecker` on the compiled module: exit 0.
- No sorry, axiom, native_decide, unsafe, implemented_by, extern, set_option, notation, macro or attribute. One instance, a decidability instance for `Good`.
- Definitions: `PanelG` has the arrows and hidden causes of the PDF, plus four private errors. Sources are finite, nonnegative and sum to 1. `Enum` means finite. `Conjecture3` and `EqualityReading` quantify over all finite alphabets.
- Not vacuous: `star_in_saturated` proves the premise of `Conjecture3`; `Rat` instantiates the field; sources always have a live state; empty alphabets carry no law.
- `saturated` has no private errors. The docstring says so. It is harmless, but the equivalence is not proved in Lean.
- Against arXiv v3 HTML and its figure file: arrows a→b, b→c, b→d, c→d and hidden causes {a,d}, {a,c}, {b,c,d} match. Conjecture 3 is worded for realizable distributions and supports, and as the converse of Eq. (9), over all cardinalities. Definition 5 allows arbitrary latent cardinalities; the paper takes them as finite without loss. The paper's conclusion also asks the question at one fixed cardinality choice; the single-size sentence answers that at (3,2,3,3).
- Against `1376a1d`: core definitions (`Source`, `Live`, `Supp`, `SuppIncl`, `LawIncl`, `PanelG`, `panelG`, `saturated`, `Good`, `star`, `Shape`, `G32`, `Test`) are unchanged apart from namespace names and comments. `Conjecture3` is new and is the contrapositive form of `InterpB`. `EqualityReading` is `InterpBEq` with its definitions unfolded. The internal lemma `every_support` now concludes `Test` instead of `Realizes`. Main theorems are restated.
- PDF Section 5 prose (axioms, no sorry, arbitrary ordered field, rationals instantiated, surjections instead of injections, no random τ): accurate.

## Not verified

- The arXiv PDF and the published journal version (only the HTML and abstract page were read), so the source of "Figure 32" is open.
- The infinite-variable remark by machine; the claim for real numbers in Lean (the PDF says it is not instantiated).
- Repository CI on the new file.

Scratch files: a scratch folder (`t.py`, `e2e.py`, `chk/extra.lean`).

- Reviewer · Claude Opus 5.6 · 2026-12-24 · `1376a1d` (sources) and the two hashes above: checked both paper files. Open: five nits; human sign-off.
