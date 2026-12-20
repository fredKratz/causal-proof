import Lean
import Figure32a

example : Figure32a.BinarySaturation := Figure32a.figure32a_saturation

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``Figure32a.disjointCase, ``Figure32a.compatibleCase,
               ``Figure32a.conflictCase, ``Figure32a.triples,
               ``Figure32a.finish_ok, ``Figure32a.lift_exact,
               ``Figure32a.figure32a_saturation,
               ``Figure32a.uniform_support, ``Figure32a.independent_support,
               ``Figure32a.Weighted.splitRow, ``Figure32a.Weighted.copy_iff,
               ``Figure32a.Weighted.disjoint_exact, ``Figure32a.Weighted.marginalize,
               ``Figure32a.Weighted.weighted_disjoint,
               ``Figure32a.Weighted.revealA, ``Figure32a.Weighted.extendD,
               ``Figure32a.Weighted.abc_nn, ``Figure32a.Weighted.ab_nn,
               ``Figure32a.Weighted.flip_exact, ``Figure32a.Weighted.sharedC_exact,
               ``Figure32a.Weighted.example_valid, ``Figure32a.Weighted.example_flip,
               ``Figure32a.Weighted.overlap_separation,
               ``Figure32a.Weighted.example_all_pairs,
               ``Figure32a.Weighted.example_needs_more_than_sharedC,
               ``Figure32a.Weighted.rescue_valid, ``Figure32a.Weighted.rescue_overlap,
               ``Figure32a.Weighted.rescue_violates, ``Figure32a.Weighted.rescue_realized,
               ``Figure32a.Weighted.rescue_full,
               ``Figure32a.Weighted.reduce_fixed, ``Figure32a.Weighted.fixed_exact,
               ``Figure32a.Both.Mean.nonneg, ``Figure32a.Both.rigid,
               ``Figure32a.Both.weights, ``Figure32a.Both.hit,
               ``Figure32a.Both.decode, ``Figure32a.Both.no_common_zero,
               ``Figure32a.Both.separate, ``Figure32a.Both.fairA,
               ``Figure32a.Both.impossible, ``Figure32a.Both.weighted_mono,
               ``Figure32a.Both.weighted_nonneg, ``Figure32a.Both.weighted_zero,
               ``Figure32a.Both.candidate_valid, ``Figure32a.Both.same_support,
               ``Figure32a.Both.candidate_excluded, ``Figure32a.Both.atom_pos,
               ``Figure32a.Both.every_support, ``Figure32a.Both.separation,
               ``Figure32a.Paper.trim_cover, ``Figure32a.Paper.trim_sum,
               ``Figure32a.Paper.live_sum, ``Figure32a.Paper.listed_live,
               ``Figure32a.Paper.weighted_cross, ``Figure32a.Paper.listed_prod,
               ``Figure32a.Paper.pack_finite, ``Figure32a.Paper.indicator,
               ``Figure32a.Paper.pack_atom, ``Figure32a.Paper.paper_exclusion,
               ``Figure32a.Paper.trivial_sum, ``Figure32a.Paper.unpack,
               ``Figure32a.Paper.correspondence, ``Figure32a.Paper.expect_joint,
               ``Figure32a.Paper.sum_exchange, ``Figure32a.Paper.single_root,
               ``Figure32a.Paper.eq3_atom, ``Figure32a.Paper.distinct_cover,
               ``Figure32a.Paper.enumeration, ``Figure32a.Paper.eq3_iff,
               ``Figure32a.Paper.eq3_excludes, ``Figure32a.Paper.finite_uniform,
               ``Figure32a.Paper.positive_atom, ``Figure32a.Paper.eq3_support,
               ``Figure32a.Paper.to_common, ``Figure32a.Paper.common_nonempty,
               ``Figure32a.Paper.same_binary_supports, ``Figure32a.Paper.scaled,
               ``Figure32a.Paper.common_target, ``Figure32a.Paper.eq3_separation,
               ``Figure32a.Profile.printed_exact, ``Figure32a.Profile.lawC_exact,
               ``Figure32a.Profile.lawC_excluded] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
    logInfo m!"{decl} checked with {axs}"
