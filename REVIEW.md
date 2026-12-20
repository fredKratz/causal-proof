# How review works

A result in this repository passes through three separate gates. Passing one
gate never implies the next.

| Gate | Who | What it establishes | Where it is recorded |
| --- | --- | --- | --- |
| 1. Machine verification | CI (`ci/check.py`, `ci/test.py`) | The pinned statement compiles from scratch, the audited theorems use only `propext`, `Classical.choice` and `Quot.sound`, and the kernel replays. | GitHub Actions run, linked from the PR |
| 2. Independent review | An agent or human who did not write the change | The statement means what the vault says it means. The proof explanation matches the Lean. The CI policy actually enforces what it claims. | Proof map in the vault, under the reviewed step |
| 3. Sign-off | A human | They accept the result as established for the research plan. | Ticked checkbox in the proof map's review queue |

Agents may perform gate 2. Only a human ticks a gate 3 checkbox. An agent
review is recorded beside the checkbox and leaves it unticked.

## Independence

- The reviewer must not be the session or person that authored the commit.
  An agent reviewer starts from a fresh context. It must not inherit the
  authoring conversation.
- Review the exact commit hash. Any later change to the reviewed declarations,
  the statement or `ci/` voids the review for the affected scope. Re-review
  only that scope.
- The reviewer reproduces every machine claim locally. A link to a green CI run
  is evidence, but it does not replace the reproduction.

## What to check

Work from the outside in. A Lean proof of the wrong statement is worthless.

1. **Statement fidelity.** Compare `Model`, `generate` and `BinarySaturation`
   (pinned in `ci/statement.txt`) with the graph and the paper. Check every
   quantifier, which variables each response function may read, and which
   latent values are allowed. Record what you compared against: the paper
   text, the figure image, or only the vault's transcription.
2. **Theorem statements of new declarations.** Print them with `#check`. Ask
   whether the conclusion would hold vacuously, or for an unrelated object. For
   example, an empirical mass over *any* list with support S has support S.
3. **Proof explanation vs Lean.** Each vault paragraph should name the
   declaration it describes. Check that the cases and constructions match.
   Lean has already checked the logic. You are checking that the prose is
   faithful.
4. **Axioms.** Run `#print axioms` on every new public theorem. Do this
   directly, not only through `ci/Audit.lean`, whose list may lag.
5. **History.** Confirm a proof commit only adds or edits what it claims. For
   example, run `git show --numstat <sha> -- Figure32a.lean`.
6. **CI policy (policy changes only).** Try to make the checker accept
   something it should reject. Use a scratch copy and never the working tree.

## Reproduction commands

```sh
python3 ci/check.py            # machine verification, prints JSON verdict
python3 ci/test.py             # negative controls
lake env lean -DwarningAsError=true Figure32a.lean
```

To replay a historical commit without touching the checkout:

```sh
d=$(mktemp -d); git archive <sha> | tar -x -C "$d"
(cd "$d" && lake env lean -DwarningAsError=true Figure32a.lean)
```

For axioms of declarations not in `ci/Audit.lean`, build in a scratch copy and
run a file containing `import Figure32a` and `#print axioms Figure32a.<name>`.

## Verdicts

- **Pass**: everything in scope checked, no findings above *nit*.
- **Pass with findings**: the result stands, with listed gaps that do not
  invalidate it, such as hardening or documentation work.
- **Changes requested**: the statement is wrong or misleading, or a claimed
  property is not proved.
- **Inconclusive**: a check could not be run. Say which one, and why.

## Recording a review

Under the reviewed step in the proof map, add the following:

```markdown
- Agent review · <date> · <reviewer: model or name> · commit `<sha>` · scope: <declarations / files>
  - Reproduced: <commands and results>
  - Verdict: <Pass | Pass with findings | Changes requested | Inconclusive>
  - Findings: <numbered, each with severity: important | nit | open-question>
```

### PR round-trip record

For a PR, also record the following under the step:

- PR number, plus full **head** and **base** hashes. A change to either voids
  the record.
- Source file and theorem name, and the intended claim in one sentence.
- **Blind reconstruction.** A reviewer who gets only the pinned Lean source, not
  the intended statement, writes down what the theorem says. Compare that with
  the intended claim.
- CI run link and the directly checked axiom report.
- Discrepancies between the reconstruction, the paper and the vault prose.
- Agent verdict, then a separate line for the final human decision.
  Only the user merges.

Findings that need work become tasks in the vault's research plan or GitHub
issues. Do not fix them inside the review. Fixes go on their own branch and
need their own review.
