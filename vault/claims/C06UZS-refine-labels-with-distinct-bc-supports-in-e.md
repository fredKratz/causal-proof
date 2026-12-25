---
id: C06UZS
type: claim
title: Refine labels with distinct BC supports in E
track: Interp B · Panel (e)
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- realizes
- exact_hit
- refined_realizes
- distinct_supports
decl_hash: 4b8164295f069c2d
commit: b141b640427a25ed3f5a6c9a43ab802c75081fc4
axioms:
- propext
- Quot.sound
human_signoff: false
---
# C06UZS: Refine labels with distinct BC supports in E

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Split A by U in a recoverable E table. Two flexible refinements of label 3 share BC=(0,0) but have unequal BC supports.

## Human-Readable Proof

- Author · Codex GPT · 2026-12-21 · `b141b64` on proof/e-row-split · L-0a048362 · Local CI, kernel replay, negative controls and build passed. Figure32a.RowSplit.realizes uses propext. exact_hit, refined_realizes and distinct_supports use propext and Quot.sound. Independent review pending.

### The selection rule

In [[C06UZR-refine-recoverable-a-labels-in-e]] a new independent copy index can accompany every old source tuple. Consequently each copy inherits all BC pairs of the original label. Here Figure32a.RowSplit.imageRow uses the original U row itself to select a child. The BC support of a child is the union of pairs reached in the rows assigned to it, restricted to cells where A takes the parent value.

1. Figure32a.RowSplit.realizes assumes an old decoder that recovers A from U,Z,B,C on every input. The child label is splitA(U,A). The function forget returns its parent. B applies forget and runs its old rule. C keeps its rule. D uses the old decoder and applies the same splitA with the U it already sees. Thus D equals the refined A without reading V. This construction works for arbitrary source types.
2. The inside and cover hypotheses require the target to be exactly the image of the refined table. They are substantive conditions. The theorem does not promise that an arbitrary prescribed list of child supports can be obtained by partitioning U.
3. In [[C06UZ-panel-e-fourteen-event-u-and-z-overlap]], label 3 occurs in row U=2 at V=0 and V=1. These columns give C=0 and C=1 respectively when B=1. In rows U=1 and U=3 it occurs only at V=1. On B=0 all these cells give C=0. RowSplit.child assigns U=2 to (3,false) and the other occurrences to (3,true).
4. RowSplit.refined lists all fourteen original rows with the false tag plus ((3,true),0,0,(3,true)) and ((3,true),1,1,(3,true)). RowSplit.exact_hit promotes an ABC match to a full assignment match because D=A. RowSplit.refined_realizes uses the previous decoder certificate and finite checks of all 100 source inputs and all 16 target events.
5. RowSplit.distinct_supports independently verifies that both children have (0,0) and (1,1), while only (3,false) has (1,0). Both are flexible. The new child's support is a strict subset here. The general probability claim C06 remains open.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `b141b64`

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

