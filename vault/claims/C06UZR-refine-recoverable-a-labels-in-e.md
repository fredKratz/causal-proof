---
id: C06UZR
type: claim
title: Refine recoverable A labels in E
track: Interp B · Panel (e)
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- Figure32a.Refine.lift_support
- Figure32a.Refine.arbitrary_overlap
decl_hash: 80b442af6cc672a2
commit: e4a0923ebef9ddcd8666509a107e3d5a8e3b91a7
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# C06UZR: Refine recoverable A labels in E

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

If A is recoverable from B,C,D in an E support, each A label may be split into arbitrarily many labels retaining its BC support, with arbitrary supported D choices. Apply to the fourteen-event witness.

## Human-Readable Proof

- Author · Codex GPT · 2026-12-21 · `e4a0923` · L-85a97350 · Local CI, kernel replay, negative controls and build passed. Figure32a.Refine.lift_support and arbitrary_overlap use propext, Classical.choice and Quot.sound. unpack and shared_pair use propext and Quot.sound. Independent review pending.

### Recoverable labels and the U selector

Start with a finite panel E support s. Assume that equal B,C,D imply equal A on s. This holds in [[C06UZ-panel-e-fourteen-event-u-and-z-overlap]] because D=A. The assumption is about the old support only.

In Figure32a.Refine.lift_support, each new event i projects to an old event proj(i). The B and C encodings are injective. The selector refineA(i,v) chooses a refined label above old A=v, and coarse removes that refinement. On the diagonal the selected A and encoded B,C equal the requested new event's coordinates. The full hypothesis requires an event at every refined ABC produced by pairing any selector with any old event. It imposes no equality on the target D values.

1. Project each source index into the original finite response table. Keep the new U index as a shared selector for A and D. A uses U,V and returns the refinement of the old label. B can recover the old A by applying coarse and can reuse its old inputs W,Z. C can recover the old B and reuse V,W.
2. If two inputs agree at D on U,Z,B,C then the old D values agree by locality. Hence old B,C,D agree and recover gives equal old A. The two new A values agree because U agrees. Color.selectEvent therefore chooses the same supported event given U and the refined ABC. This verifies D locality without granting D access to A.
3. Every output lies in the target by full. When all four source indices equal i, the old table returns the projected event's values. The new ABC matches event i, so selectEvent prefers i itself. This covers every D variant as well.

Figure32a.Refine.unpack recovers the original event and copy number from i+14h. Theorem arbitrary_overlap applies lift_support to all 14k events with k positive, pairing both A and D with h and leaving B,C unchanged. Theorem shared_pair exhibits (A,B,C,D)=((7,h),0,1,(7,h)) for each h in Fin k. Distinct second coordinates give distinct labels. Rows 8 and 10 also retain their original collisions.

This proves unbounded multiplicity at a shared pair. The copies retain the parent's BC set. Arbitrary differences in the other BC pairs of sibling labels and prescribed probabilities remain open. See [[C06-UZ-refinement]].

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `e4a0923`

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

