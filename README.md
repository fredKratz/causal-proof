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

For independent review, record the commit hash, declaration and findings in
the proof map. Use a separate branch and worktree for proposed code changes.
