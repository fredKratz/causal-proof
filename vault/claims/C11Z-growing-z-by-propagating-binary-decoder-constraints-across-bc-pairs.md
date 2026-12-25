---
id: C11Z
type: claim
title: Growing Z by propagating binary decoder constraints across BC pairs
track: Interp B · Panel (e) support
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- Figure32a.GrowingZ.extendPlan
- Figure32a.GrowingZ.criterion
decl_hash: 80b442af6cc672a2
commit: 6c648581fe97df8219f937a9d84767dac9c84417
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# C11Z: Growing Z by propagating binary decoder constraints across BC pairs

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

For fixed A rows and C responses and one safe base plan, a Z-indexed family of B responses exists exactly when each required event has a location whose forced binary choice propagates consistently.

## Human-Readable Proof

**GrowingZ.conflict.** Fix A(u,v) and C(b,v,w). Each Z state specifies a binary plan indexed by (a,w). A forbidden output bans its bit at that index via a self-pair. Two cells in the same U row with different labels cannot choose the same bit if that produces the same C. This includes cells at different V and W. Check all rows together because the plan cannot read U.

**GrowingZ.extendPlan.** Start with one safe plan. Force the bit needed by a target. When a forbidden pair has one endpoint forced to its forbidden bit, force the opposite bit at the other endpoint. Any satisfying plan must respect these steps by induction. Conversely, if no index is forced both ways, overwrite the base precisely at forced indices. A new violation would have a forced endpoint, which would have forced the other endpoint away from the violation. A violation between unchanged endpoints contradicts safety of the base.

**GrowingZ.criterion.** For a nonempty ABC target and an A default, exact decoding is equivalent to one safe base plus a consistent witness location per event. Necessity follows by reading the actual plans. For sufficiency take Z to be the target triples. Extend each witness separately. D chooses a cell matching U,Z,B,C. Safety ensures all matching cells have the same A. For unseen inputs it returns the default.

**GrowingZ.realizes.** With D=A and a finite list exactly matching those triples, RowSplit.realizes gives Realizes E. Finding suitable rows, C responses and a safe base for arbitrary supports remains open. See [[C11Z-replay]] and [[CBBZ-boundary]].

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `6c64858`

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
- Author · Codex GPT gpt-1 · 2026-12-21 · 6c648581fe97df8219f937a9d84767dac9c84417 · submitted for independent review.
- Pushed 6c64858 for independent review in [PR 50](https://github.com/fredKratz/causal-proof/pull/50). Separate from the panel (g) result.
