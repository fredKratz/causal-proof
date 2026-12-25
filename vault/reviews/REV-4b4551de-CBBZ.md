---
type: review
review_id: "REV-4b4551de"
claim_id: "CBBZ"
reviewer: "gemini-neon"
commit: "0b4aa52f7ff822402f0b353e76fcd2e40b8e6210"
verdict: "pass_with_findings"
---
# Gate 2 Review · REV-4b4551de (CBBZ)

- **Reviewer:** `gemini-neon`
- **Commit:** `0b4aa52f7ff822402f0b353e76fcd2e40b8e6210`
- **Verdict:** **pass_with_findings**

## Blind Reconstruction (Submitted Before Unsealing Intent)

Commit 0b4aa52f7ff822402f0b353e76fcd2e40b8e6210 appends namespace Figure32a.Compatible (+140/-0 in Figure32a.lean only, stacked on Figure32a.Five). It proves four theorems: (1) rows_iff: for fixed B-response side : A -> W -> Z -> B, C-response emit : B -> V -> W -> C, and allowed : A -> B -> C -> Prop (with inhabited A), Covers (every allowed triple is hit by some CompatibleRow r : V -> A that is sound everywhere and uniquely decodable from (B,C,Z)) is equivalent to HasDecoder (existence of U, label : U -> V -> A, and readD : U -> Z -> B -> C -> A); (2) compatible_realizes: for nonempty s : Fin n -> Assignment (Visible A B C D) matching allowed, Covers implies ProfileTest.Realizes E s (lifting D=A via RowSplit.realizes and restoring arbitrary D via Refine.lift_support); (3) restrict_columns: Covers for arbitrary V implies Covers on at most n columns Fin n -> V; (4) binary_recipe: specializes compatible_realizes to binary B, W, Z (Bool) using two 5-role schedules (schedule alt role w z). Scope: exact row-compatibility characterization for fixed (side, emit) plus a sufficient binary (W,Z) recipe; does not prove universal BinaryReduced/BinaryAll.

## Findings

- **[minor]** Commit 0b4aa52 is stacked on proof/e-five (3d83383) rather than current origin/main (190cf79); rebase or merge onto origin/main before PR merge.
- **[minor]** Four new Figure32a.Compatible theorems are not yet registered in ci/Audit.lean (expected; add in a separate policy PR after merge).

## Gate 3 Human Sign-Off

- [ ] Human sign-off for `CBBZ` at `0b4aa52` (only you tick this)
