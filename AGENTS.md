# Agent coordination

Rules for every agent (Claude, Codex or other) and human working in this
repository. Read this first, then [REVIEW.md](REVIEW.md) if you are reviewing.

## Sources of truth

| What | Where |
| --- | --- |
| Research goal, plan and evidence log | Vault: `Engineering/Projects/Causal Equivalence/Causal-Equivalence.md` |
| Proof structure, review queue, review records | Vault: `Engineering/Projects/Causal Equivalence/Figure 32a proof map.md` |
| Mathematical argument | Vault: `Engineering/Projects/Causal Equivalence/Figure 32a.md` |
| Lean proof and CI policy | This repository, `main` on GitHub |

The vault is `~/Vaults/Personal`. Status lives in the vault and code lives
here. Do not duplicate status tables in the repository.

## Roles

An agent takes exactly one role per task. It states that role in its first
vault note or PR description.

- **Author** writes proofs or definitions on a `proof/<topic>` branch.
- **Policy author** changes `ci/`, `.github/`, the toolchain or lake files on a
  `policy/<topic>` branch. Never mix these files with proof changes. CI rejects
  a PR that touches both.
- **Reviewer** follows [REVIEW.md](REVIEW.md). Reviewers write only to the
  vault, plus scratch copies outside the checkout. They make no commits to the
  branch under review.
- **Coordinator** keeps the vault queue current and assigns work. A
  coordinator never signs off.

An agent may not review its own work, or work authored in a conversation it
inherited.

## Claiming work

1. Before starting, add a claim line under the vault task:
   `- Claimed · <agent/model> · <date> · branch <name>`.
2. Check for an existing claim first. If one is younger than 24 hours, pick
   other work or ask the human.
3. When finished or abandoning the work, replace the claim with a result line:
   a commit, PR, review record or "released".

## Branches and files

- Use one branch per task, and a separate git worktree when another session is
  active in this checkout.
- Only one writer touches `Figure32a.lean` at a time. Proofs are appended in new
  `namespace Figure32a` blocks so that earlier lines and reviews stay valid.
  Editing an existing declaration voids its review. Say so in the PR.
- New theorems that should be machine-audited need a separate policy PR adding
  them to `ci/Audit.lean`.
- Every new Lean file must be registered in `ci/check.py`. The checker rejects
  unregistered files.

## Hard limits

- Do not merge PRs, enable auto-merge, force-push or delete branches.
- Do not tick a human sign-off checkbox in the vault.
- Do not edit `ci/statement.txt` or the pinned prefix of `Figure32a.lean` except
  in a policy PR that explains the change in mathematical terms.
- Machine verification passing is not a mathematical result. Never write that
  something is "proved" in the vault without naming the commit, declaration and
  axiom report.
- Run untrusted or mutated Lean only in a scratch copy. Elaboration can run
  arbitrary IO through `#eval`.

## Handoff note

End every task with a short note in the vault, under the relevant step:

```markdown
- <role> · <agent/model> · <date> · `<sha>`: <what changed or was checked>. Open: <what is left>.
```

## Commands

```sh
python3 ci/check.py && python3 ci/test.py   # full machine verification
lake env lean Figure32a.lean                # quick rebuild with axiom report
```

Toolchain: Lean 4.33.1 via elan, Std only.
