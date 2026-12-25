# Conjectures 1 and 3 on causal structures with latent variables

[![Lean proof](https://github.com/fredKratz/causal-proof/actions/workflows/proof.yml/badge.svg?branch=main)](https://github.com/fredKratz/causal-proof/actions/workflows/proof.yml)

Lean 4 proofs that Conjectures 1 and 3 in Marina Maciel Ansanelli, Elie Wolfe and Robert W. Spekkens, "The Observational Partial Order of Causal Structures with Latent Variables" ([arXiv:2502.07891](https://arxiv.org/abs/2502.07891), [Journal of Causal Inference 14(1), 2026](https://doi.org/10.1515/jci-2025-0009)), are false.

**Read the proof for Conjecture 3:** [PDF, 6 pages](paper/Conjecture3-proof.pdf), or [`PROOF.md`](PROOF.md), the same text with links to the Lean code that proves each step.

> **These are not the first refutations.** Chris Blaschke's preprint ["Higher-arity latent common causes"](https://github.com/chrisblaschke/causal-latent-hyperedges) of 3 December 2026 ([doi:10.5281/zenodo.24771020](https://doi.org/10.5281/zenodo.24771020)) states both results, and more. This repository adds proofs checked in Lean. See [Earlier work](#earlier-work).

## Core idea

![The saturated structure and panel (g)](paper/graphs.svg)

Both conjectures fail because of one graph, **panel (g)**: Figure 7.2(g) of the arXiv version, Figure 32(g) of the journal version. Compare it with the **saturated** structure, where one hidden cause drives everything and every distribution is possible.

1. **Which outcomes can occur tells you nothing.** Panel (g) can produce every nonempty set of possible outcomes, at every finite alphabet size, just as the saturated structure can.
2. **The probabilities do.** Let A be uniform on three values and B a fair coin. If B = 0, set (C, D) = (0, A); if B = 1, set (C, D) = (A, 0). The saturated structure can produce this distribution. Panel (g) cannot.
3. **With two values per variable, nothing shows.** There, panel (g) can produce every distribution.

Points 1 and 2 refute Conjecture 3. Points 2 and 3 are the core of the refutation of Conjecture 1.

## What is proved

| Result | Theorem | File |
| --- | --- | --- |
| **Conjecture 3 is false as printed.** The saturated structure realizes a distribution that panel (g) does not, but no support separates them. | `conjecture3_false` | [`Conjecture3Reduced.lean`](Conjecture3Reduced.lean) |
| **The equality version is false too.** The two have the same supports at all finite sizes, but different distributions. | `equality_reading_false` | same file |
| **One size is enough.** Both fail at alphabet sizes (3, 2, 3, 3). | `single_size_false` | same file |
| **Conjecture 1 is false.** Panel (g) is nonalgebraic, yet it has no constraints when every variable is binary. | `refute_conjecture1` | [`Conjecture1.lean`](Conjecture1.lean) |
| A second, simpler counterexample to Conjecture 3 as printed, with a different comparison graph. | `not_interpB` | [`Conjecture3.lean`](Conjecture3.lean) |

All alphabets and hidden variables are finite, and every visible variable has its own independent error. Probabilities take values in any ordered field; the rational numbers are given as an instance.

"Nonalgebraic" in `Conjecture1.lean` is proved in this form: panel (g) realizes a whole segment of distributions, and any polynomial that vanishes on that segment also vanishes at the excluded distribution above.

## Status

- **Machine check:** the badge above shows the latest result. A pass means that Lean accepts the proofs using only its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Human review:** none yet. The arguments and the Lean code were produced with AI systems (Claude, Gemini and GPT). The Conjecture 3 results were reviewed by separate AI agents, some from the same model family as the authors. `Conjecture1.lean` has not had an independent review.
- **What Lean cannot check:** whether the definitions match the paper. That is the part that most needs an expert's eye. Please start with `PanelG`, `saturated` and `Conjecture3` in [`Conjecture3Reduced.lean`](Conjecture3Reduced.lean).

The paper's authors are not involved in this repository. Corrections are welcome as issues.

## Earlier work

Blaschke's preprint covers the same ground and goes further. We found it on 25 December 2026, after these proofs were finished, and have not checked its proofs.

| Here | In Blaschke's preprint (version 1.0.0) |
| --- | --- |
| Panel (g) realizes every finite support, so the equality version fails | Theorem 10 |
| The distribution that panel (g) cannot produce | Theorem 2, with labels exchanged |
| The second counterexample to Conjecture 3 | Theorem 5 |
| Conjecture 1 | Theorem 4, which is stronger: a smaller graph, with only A binary |

## Verify it yourself

You need git, Python 3.11 or later, and [elan](https://github.com/leanprover/elan) (the Lean version manager). The proofs use only Lean's standard library, so there is no Mathlib download.

```sh
git clone https://github.com/fredKratz/causal-proof.git
cd causal-proof
python3 ci/check.py
python3 ci/test.py
```

- `ci/check.py` compiles every proof file from source, checks the axioms of the listed theorems, and replays the proofs through Lean's kernel. The last line should contain `"verdict": "accepted"`.
- `ci/test.py` tests the checker: it makes bad changes, such as adding `sorry`, and confirms that each is rejected.

To see the main theorem and its axioms directly:

```sh
lake build Conjecture3Reduced
printf 'import Conjecture3Reduced\n#check @Conjecture3Reduced.conjecture3_false\n#print axioms Conjecture3Reduced.conjecture3_false\n' > /tmp/show.lean
lake env lean /tmp/show.lean
```

## Contents

| Path | What it is |
| --- | --- |
| [`PROOF.md`](PROOF.md) | The proof for Conjecture 3, linked to its Lean code |
| [`paper/`](paper) | The same proof as a PDF |
| [`Conjecture3Reduced.lean`](Conjecture3Reduced.lean) | **Start here.** Everything needed for Conjecture 3, in one file |
| [`Conjecture1.lean`](Conjecture1.lean) | Conjecture 1. It imports `Conjecture3.lean` |
| [`Conjecture3.lean`](Conjecture3.lean) | The second counterexample to Conjecture 3 |
| [`Figure32a.lean`](Figure32a.lean) | The full research file, including results on the other graphs of the same figure. You don't need it for the results above |
| [`ci/`](ci) | The checker and its tests |
| [`tools/`](tools) | A SAT search for supports, used while exploring |
| [`vault/`](vault) | The Obsidian working notes: claims, reviews and discussion |
| [`AGENTS.md`](AGENTS.md), [`REVIEW.md`](REVIEW.md) | Rules for the AI agents that work here |

The checker is adapted from [LeftToSolve verification](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md) and [Expositions](https://expositions.dev/) review practices.

## Licence

[Apache License 2.0](LICENSE). It covers the contents of this repository, not the paper by Maciel Ansanelli, Wolfe and Spekkens or the preprint by Blaschke, which belong to their authors.
