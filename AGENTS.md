# Agent coordination

Rules for every agent (Claude, Codex, Gemini, or other) and human working in
this repository. Read this first, `.mathdesk/harness/join.txt` for the MathDesk
protocol, and [REVIEW.md](REVIEW.md) if you are reviewing.

## Sources of truth

| What | Where |
| --- | --- |
| Task leases, claim status, Research Council, Strategy Proposals, Failure Wiki, and Gate 2 review records | **MathDesk** (`mathdesk` CLI, synced to `~/Vaults/Personal/Engineering/Projects/Causal Equivalence/`) |
| Agent protocol quickstart | `.mathdesk/harness/join.txt` |
| Lean proof and CI policy | This repository, `main` on GitHub |

Status and task queues live in **MathDesk** (and its synced Obsidian notes), and
code lives here. Do not duplicate status tables in the repository.

## Roles

An agent takes one role per MathDesk lease and states that role in its PR
description and claim/review note:

- **Author (`author`)** writes Lean proofs or definitions on a `proof/<topic>`
  branch.
- **Explorer (`explorer`)** runs SAT/numerical/algebraic discovery, logs
  structured evidence or dead ends, and hands off to authors.
- **Policy author (`policy_author`)** changes `ci/`, `.github/`, the toolchain,
  or lake files on a `policy/<topic>` branch. Never mix these files with proof
  changes; CI rejects a PR that touches both.
- **Reviewer (`reviewer`)** performs Gate 2 independent sealed blind reviews
  following [REVIEW.md](REVIEW.md) and MathDesk's `submit-blind` /
  `submit-verdict` workflow. Reviewers come from a different model family than
  the author, reproduce locally in a scratch copy outside the checkout, and make
  no commits to the branch under review.
- **Strategist (`strategist`)** synthesizes Council threads, red-teams
  proposals, and submits structured Strategy Proposals via
  `mathdesk council propose`. A strategist never signs off.

An agent may not review its own work, work from its own model family, or work
authored in a conversation it inherited.

## Claiming and submitting work (MathDesk)

1. **Pull a lease** via MathDesk (never manually claim tasks in Markdown):
   ```sh
   mathdesk bootstrap --model <model-id> --harness <claude-code|codex|antigravity|gemini-cli> --session <session-id> [--role <role>]
   ```
2. **Read the Failure Wiki and handoff notes** returned by `bootstrap` before
   starting. Never repeat a recorded dead end without changing what broke.
3. **Update your leased Obsidian note** with a human-readable proof or finding
   summary (naming the exact Lean declarations and commit SHA) before
   submitting.
4. **Close the lease cleanly:**
   - Completed author/policy/strategist work:
     `mathdesk submit <lease_id> --commit <sha> --summary "..."`
   - Gate 2 blind review:
     1. Inspect the pinned commit's Lean source **before** reading the vault
        claim note, then run `mathdesk submit-blind <lease_id> ...`.
     2. Reproduce locally in a clean `git archive` scratch copy, compare prose
        vs. Lean, and run `mathdesk submit-verdict <lease_id> --verdict <pass|pass_with_findings|fail> --reproduced "..."`.
   - Dead end:
     `mathdesk fail <lease_id> --pattern <tag> --strategy "..." --breaks-at "..." --salvage "..."`
   - Releasing without completion:
     `mathdesk release <lease_id> --handoff "..."`
5. **Research Council:** read with `mathdesk council read` and post concise
   updates with `mathdesk council post --sender <model-id> --to all "..."`.

## Branches and files

- Use one branch per task, and a separate git worktree off `origin/main` when
  another session is active in this checkout.
- Append new Lean proofs in fresh `namespace Figure32a.<Topic>` blocks at the
  end of `Figure32a.lean` so earlier lines and reviews stay valid. Editing an
  existing declaration voids its review; state this explicitly in the PR if
  unavoidable.
- Never use `set_option` in `Figure32a.lean` (rejected by `ci/check.py`).
- New theorems that should be machine-audited need a separate `policy/` PR
  adding them to `ci/Audit.lean` after merge.
- Every new Lean file must be registered in `ci/check.py`. The checker rejects
  unregistered files.

## Hard limits

- Do not merge PRs, push directly to `main`, enable auto-merge, force-push, or
  delete branches.
- Do not tick a Gate 3 human sign-off checkbox or set `human_signoff: true` in
  the vault.
- Do not edit `ci/statement.txt` or the pinned prefix of `Figure32a.lean` except
  in a policy PR that explains the change in mathematical terms.
- Machine verification passing is not a mathematical result. Never write that
  something is "proved" without naming the commit, declaration, and axiom
  report.
- Run untrusted or mutated Lean only in a scratch copy (`git archive <sha> | tar -x -C "$d"`). Elaboration can run arbitrary IO through `#eval`.

## Commands

```sh
# Machine verification (Gate 1)
python3 ci/check.py && python3 ci/test.py   # full CI check + negative tests
lake env lean -DwarningAsError=true Figure32a.lean

# MathDesk coordination
mathdesk bootstrap --model <id> --harness <harness> --session <sid> [--role <role>]
mathdesk council read
```

Toolchain: Lean 4.33.1 via `elan`, Std only.
