---
id: C18
type: claim
title: Interpretation B of Conjecture 3 fails for the comparator and panel (g)
track: Interp B · Refutation
polarity: refutes
problem: '[[_Problem]]'
status: gate2_pass
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- Figure32a.Refute.not_interpB
- Figure32a.Refute.star_excluded
- Figure32a.Refute.star_realized
- Figure32a.Refute.supports_incl
decl_hash: 80b442af6cc672a2
commit: 5b918c682b54245337a29d01cf1a8342ce562ab4
axioms:
- Classical.choice
- Quot.sound
- propext
human_signoff: false
---
# C18: Interpretation B of Conjecture 3 fails for the comparator and panel (g)

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Let G0 have arrows b->c, b->d, c->d and one latent {a,c,d}. At every finite cardinality every G0 support is a support of Figure 32(g), but the uniform three-label coin law is a law of G0 and not of (g). So InterpB fails for (G0, g).

## Human-Readable Proof

- Author · Claude Opus 5.5 · 2026-12-21 · `5b918c6` · [PR #49](https://github.com/fredKratz/causal-proof/pull/49). check.py and test.py pass. **Independent review pending.** Axioms of `not_interpB`: propext, Classical.choice, Quot.sound.

**The two graphs.** `PanelG` is Definition 5 for Figure 32(g): arrows a→b, b→c, b→d, c→d and latents U {a,d}, V {a,c}, W {b,c,d}. `Comparator` (G₀) has arrows b→c, b→d, c→d and one latent {a,c,d}. Every node has a private error in both.

**The law (`Good`, `star`).** a is uniform on {0,1,2} and b is an independent fair coin. If b = 0 then (c,d) = (0,a). If b = 1 then (c,d) = (a,0).

**It is a law of G₀ (`star_realized`).** Take the latent to be a, and b a private coin. c and d read a and b.

**It is not a law of (g) (`star_excluded`).**
1. Fold the private errors into U, V, W (`prod`, `sum_prod`). On states of positive weight the output always satisfies `Good`.
2. b depends on a and W only, and W is independent of a. So each label gets b = 0 with probability 1/2 (`half` inside the proof).
3. `share`: any two labels x ≠ y occur together in one row (same u) or one column (same v). Otherwise their rows and columns are disjoint, so 1/3 ≤ pq and 1/3 ≤ (1−p)(1−q), which `no_box` rules out.
4. If they share a row, no w gives both b = 0: then c = 0, so d would read the same input (0,0,u,w) for both. If they share a column, no w gives both b = 1: then c would read the same (1,v,w).
5. `no_plan`: with one-half marginals, P(both 0) = P(both 1). One is zero, so both are, and w almost surely gives x and y different values of b. Three labels cannot be pairwise different in a binary b.

**Every G₀ support is a (g) support (`supports_incl`, `mixed_support`).** In G₀ any label a that occurs meets any value b that occurs.
- *One value of b.* V is an event and supplies c. U is an event e, read as the table that sends c(e) to e and every other c to a fixed event with that c. a and d are read from the table.
- *At least two values of b.* Fix a label r. U and V are (event, bit) pairs, and a is the label of u if u = v, otherwise r. For the target event, W gives r one value of b and all other labels a different one. So b and W tell c and d whether a = r. If not, u = v and both know the event. `pick` returns the target's (c,d) where it applies.
- `from_table` turns the table into a mechanism whose sources give every state positive weight.

**Conclusion (`not_interpB`).** `InterpB` fails for the ordered pair (G₀, (g)).

### Limits
- `InterpB` is our profile reading of the converse of Eq. (9). A human must confirm that Conjecture 3 means this and allows G₀ as a comparator.
- Latent sources are finite. The hand argument does not use finiteness, but that is not in Lean.
- Nothing here settles (saturated, g), (e) or (f) under Interpretation B. Those still need the support saturation of C17 or C11 and C12.
- Gemini's `5b3fbeb` (C16) proves the exclusion half independently.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `5b918c6`

> [!note]- Formal Lean Proof (auto-synced from Git)
> ```lean
> import Std
> namespace Figure32a
> abbrev Bit := Bool
> abbrev Pair := Bit × Bit
> abbrev Outcome := Bit × Bit × Bit × Bit
> abbrev Plans := Bit → Pair
> 
> -- U = (row, coin), V = column, W = a permitted response plan.
> -- The subtype constrains W alone. Every combination of U,V,W is used.
> structure Model where
>   allow : Plans → Prop
>   A : (Bit × Bit) → Bit → Bit
>   B : Bit → Subtype allow → Bit
>   C : Bit → Bit → Subtype allow → Bit
>   D : Bit → Bit → (Bit × Bit) → Bit
> 
> def generate (m : Model) (u : Bit × Bit) (v : Bit) (w : Subtype m.allow) : Outcome :=
>   let a := m.A u v
>   let b := m.B a w
>   let c := m.C b v w
>   (a,b,c,m.D b c u)
> 
> def support (m : Model) (x : Outcome) : Prop :=
>   ∃ u v w, generate m u v w = x
> 
> def BinarySaturation : Prop :=
>   ∀ S : Outcome → Prop, (∃ x, S x) → ∃ m : Model, ∀ x, support m x ↔ S x
> 
> -- A triple generator also returns a decoder for A using only R,B,C.
> structure Core (T : Bit → Pair → Prop) where
>   allow : Plans → Prop
>   A : Bit → Bit → Bit
>   B : Bit → Subtype allow → Bit
>   C : Bit → Bit → Subtype allow → Bit
>   readA : Bit → Pair → Bit
>   sound : ∀ r v w, let a := A r v; let b := B a w; let p := (b,C b v w)
>                    T a p ∧ readA r p = a
>   cover : ∀ a p, T a p → ∃ r v w, A r v = a ∧ B a w = p.1 ∧ C p.1 v w = p.2
> 
> open Classical
> variable {T : Bit → Pair → Prop}
> 
> theorem disjointCase (h : ∀ a p, T a p → ¬ T (!a) p)
>     (a₀ : Bit) (p₀ : Pair) (h₀ : T a₀ p₀) : Nonempty (Core T) := by
>   let act := fun a => ∃ p, T a p
>   let sel := fun v => if act v then v else a₀
>   have live (v) : act (sel v) := by
>     unfold sel
>     split
>     · assumption
>     · exact ⟨_,h₀⟩
>   refine ⟨{ allow := fun w => ∀ a, act a → T a (w a)
>             A := fun _ v => sel v
>             B := fun a w => (w.val a).1
>             C := fun _ v w => (w.val (sel v)).2
>             readA := fun _ p => decide (T true p)
>             sound := ?_
>             cover := ?_ }⟩
>   · intro r v w
>     have ht := w.property _ (live v)
>     refine ⟨ht, ?_⟩
>     change decide (T true (w.val (sel v))) = sel
> ```
<!-- MATHDESK:FORMAL_END -->

## Reviews & Provenance

_No Gate 2 review recorded yet._
- Supplementary reviewer · Codex · 5b918c6 · [Pass with findings](https://github.com/fredKratz/causal-proof/pull/49#issuecomment-7916204191). Directional converse only. See [[Figure 32a proof map]].
- Policy author · Gemini Neon (`gemini-1`, lease `L-40a819f3`) · 2026-12-21 · `af5b54b` · [PR #52](https://github.com/fredKratz/causal-proof/pull/52): added all 32 `Figure32a.Refute.*` theorems (plus 50 other newly merged theorems on `main` `c87e035`) to `ci/Audit.lean`; `ci/check.py && ci/test.py` passed (289 audited theorems). Open: non-Gemini Gate 2 review and merge of PR #52.
