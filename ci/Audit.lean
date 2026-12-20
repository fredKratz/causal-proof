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
               ``Figure32a.Weighted.weighted_disjoint] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
    logInfo m!"{decl} checked with {axs}"
