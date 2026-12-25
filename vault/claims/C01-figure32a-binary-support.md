---
id: C01
type: claim
title: Figure 32(a) realizes every binary support
problem: '[[_Problem]]'
status: gate2_pass
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- figure32a_saturation
- independent_support
decl_hash: ''
commit: c5c8443
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
track: Baseline
polarity: proves
---
# C01: Figure 32(a) realizes every binary support

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Every nonempty binary support $S \subseteq \{0,1\}^4$ is realizable by Figure 32(a) with independent uniform finite latents (`figure32a_saturation`, `independent_support`, PRs #1–2).

## Human-Readable Proof

> Write the mathematical argument here. Each paragraph should name the Lean declaration it corresponds to so Gate 2 reviewers can verify prose-vs-Lean fidelity.

See [[Figure 32a]] for the full narrative. Merged on `main` and audited (`[propext, Classical.choice, Quot.sound]`).

### Human-Interpretable Lean Guide (`Figure32a.lean`, `c5c8443`, PRs #1–#2)

- **Graph encoding (`Model`, `generate`, `BinarySaturation`):** The Lean structure `Model` enforces Figure 32(a)'s exact parent sets by type signature: $A = A(U,V)$, $B = B(A,W)$, $C = C(B,V,W)$, and $D = D(B,C,U)$, where $U \in \{0,1\}^2$ is `{a,d}`, $V \in \{0,1\}$ is `{a,c}`, and $W$ ranges over a subtype of permitted response plans `Bit → Bit × Bit` for `{b,c}`. No variable can read a forbidden parent.
- **Triple core (`Core`, `disjointCase`, `compatibleCase`, `conflictCase`, `triples`):** Project any nonempty binary support $S \subseteq \{0,1\}^4$ to $(A,B,C)$ (`project S`). Every nonempty triple relation falls into one of three exhaustive cases — disjoint $(B,C)$ slices across $A$, compatible pairs that fit without $(B,C)$ clash, or a single forced conflict cell separated by an extra $V$-column. In every case, `Core` also provides `readA`, allowing $D$ to decode $A$ from $(U_1, B, C)$ without a forbidden $A \to D$ arrow.
- **Lifting $D$ (`finish`, `liftCore`, `lift_exact`, `figure32a_saturation`):** Using the unused private coin $U_2$, `finish` outputs $U_2$ whenever allowed and flips it otherwise, yielding `support (liftCore S g) x ↔ S x` for every nonempty $S$.
- **Independent uniform probabilities (`plans_once`, `latent_independent`, `uniform_support`, `independent_support`):** Enumerating the Cartesian product $U \times V \times W$ without duplicates (`plansFor`) produces normalized, nonnegative rational masses under an independent product law (`Independent m`) whose strictly positive support is **exactly** $S$. (Scope: guarantees *some* law realizes every binary support, not arbitrary prescribed weights.)

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `c5c8443`

> [!note]- Formal Lean Proof (auto-synced from Git)
> ```lean
> theorem figure32a_saturation : BinarySaturation := by
>   intro S hs
>   obtain ⟨⟨a,b,c,d⟩,hx⟩ := hs
>   obtain ⟨g⟩ := triples (T := project S) a (b,c) ⟨d,hx⟩
>   exact ⟨liftCore S g, lift_exact S g⟩
> 
> #print axioms figure32a_saturation
> end Figure32a
> 
> namespace Figure32a
> open Classical
> 
> theorem independent_support (S : Outcome → Prop) (hs : ∃ x, S x) :
>     ∃ m : Model, 0 < (latent m).length ∧
>       (plansFor m).Nodup ∧ (∀ w : Subtype m.allow, w ∈ plansFor m) ∧
>       Independent m ∧
>       (outcomes.map (mass (observed m))).sum = 1 ∧
>       (∀ x, 0 ≤ mass (observed m) x) ∧
>       ∀ x, 0 < mass (observed m) x ↔ S x := by
>   obtain ⟨m,hpos,hnorm,hzero,hS⟩ := uniform_support S hs
>   have size : (draws m).length = (latent m).length := by
>     rw [← latent_draws,List.length_map]
>   rw [size] at hpos
>   refine ⟨m,hpos,plans_once m,allPlans m,latent_independent m,?_⟩
>   unfold observed
>   rw [latent_draws]
>   exact ⟨hnorm,hzero,hS⟩
> 
> end Figure32a
> ```
<!-- MATHDESK:FORMAL_END -->

## Reviews & Provenance

_No Gate 2 review recorded yet._
