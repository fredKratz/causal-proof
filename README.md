# Figure 32(a) · Binary support

Run `lake build` from this directory with Lean 4.33.1. For a fresh check
including the axiom report, run `lake env lean Figure32a.lean`.
Only Lean Std is required.

[Paper, §7.3](https://doi.org/10.1515/jci-2025-0009) · [Proof map](obsidian://open?vault=Personal&file=Engineering%2FProjects%2FCausal%20Equivalence%2FFigure%2032a%20proof%20map)

## Review order

1. Check Model and generate against the diagram. The independent sources are
   U = (row, coin), V = column and W = plan. The predicate allow restricts W
   alone. All combinations occur. Nonempty S forces a nonempty W in the witness.
2. Inspect Core.sound and Core.cover. The three cases in triples generate ABC
   and permit A to be decoded from row, B and C.
3. Check lift_exact. The coin can select either allowed D without affecting ABC.
4. Check figure32a_saturation against BinarySaturation. The theorem concerns
   the image of a finite product. Arbitrary probability weights remain open.

For independent review, follow [REVIEW.md](REVIEW.md) and record the commit
hash, declaration and findings in the proof map. Agents coordinate through
[AGENTS.md](AGENTS.md). Use a separate branch and worktree for proposed code changes.

## Machine verification

From the repository root run:

```sh
python3 ci/check.py
python3 ci/test.py
```

The same commands run on GitHub pull requests, pushes to main and manual runs.
Only a successful job including the negative controls counts as a machine pass.
The first command prints JSON with the source SHA-256. Rejected means source
policy failed. Inconclusive means a build, audit, replay or setup step failed.
Inspect the log in either case. Both return nonzero.

The checker compares the model through BinarySaturation with ci/statement.txt
(from 6027ade), compiles from scratch with warnings treated as errors,
checks the target type, audits transitive axioms for the fourteen theorems listed
in ci/Audit.lean and runs leanchecker. Only propext, Classical.choice and
Quot.sound are allowed. The audit file is written into the build directory only
after the proof has been elaborated, and the checker requires one "checked with"
line per listed theorem. The conservative token filter includes comments and
rejects every `#` except the final `#print axioms figure32a_saturation`. Register any new Lean files
and review the declaration list in ci/Audit.lean before expanding scope.

Keep policy changes separate from proof submissions. Independently review
workflow, statement and checker changes. A PR can edit its own workflow, so
this check alone cannot enforce trust against a malicious submitter.
Use isolated runners without secrets for untrusted code. Require the verify
job and independent approval with stale reviews dismissed on protected main
where supported. No automated merge, publication or mathematical sign-off.

Adapted from [LeftToSolve verification](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)
and [Expositions](https://expositions.dev/) review practices.
