---
id: C17A
type: claim
title: Panel (g) realizes these cases of C17
track: Conjecture 3 · equality
polarity: proves
problem: '[[_Problem]]'
status: open
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- one_forced
- table_realizes
- one_home
- case_b
- anchored
- single_pivot
- shared_plans
- injective_sides
- two_flexible
- hub
- hub_two
- one_private_label
- disjoint_private
- three_flexible
decl_hash: 80b442af6cc672a2
commit: ''
axioms: []
human_signoff: false
---
# C17A: Panel (g) realizes these cases of C17

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Partial results towards C17. **C17 stays open, and nothing below has had an independent review.**

**Setting.** A support is a finite nonempty set of outcomes (a,b,c,d). The alphabets are arbitrary. A *label* is a value of A. It is *forced* at b if b is its only B value, and *flexible* if it has more than one. A label *has* c at b if it occurs with (b,c). A value c is *public* at b if some label forced at b has it, otherwise *private*. A *forced side* is a B value at which some label is forced.

Panel (g) realizes the support if any one of these holds:

1. There is at most one forced side.
2. *One home.* Each flexible label uses exactly one side with public values, and all its values there are public.
3. Some flexible label has a private value at every B value it uses.
4. *Single pivot.* There is a flexible label g such that, at every forced side, each other flexible label shares a public value with g.
5. There are at most two flexible labels.
6. There are at most two B values and at most three flexible labels.
7. There are at most two B values and, at one of them, no private value belongs to two flexible labels.

Cases 1 to 5 hold for any number of B values. "Panel (g) realizes" means `ProfileTest.Realizes G32`, the shape form of the panel. The Lean statements are in the namespaces `Figure32a.OneForced` and `Figure32a.PanelGCases`.

## Human-Readable Proof

All results are at commit `72246f630ffe821900ea2f41a55464a6ca9677c8` on `proof/c17-cases`, with axioms propext, Classical.choice and Quot.sound. Machine checking is not an independent review, and C17 itself stays open.

**`table_realizes`: a table gives a mechanism.** U picks a row, V a column and W a plan. A shows the label in the cell. B depends on the label and the plan, C on b, the column and the plan. Suppose every emitted (a,b,c) is in the support, equal (b,c) in one row and plan imply equal a, and every (a,b,c) of the support is emitted somewhere. Then D recovers a from b, c, the row and the plan, and outputs a matching d. One row, column and plan per event is enough, so the index types may be infinite.

**Words used below.** A *filler* for a public pair (b,c) is a label forced at b that has c. A cell holds a filler when the row's label lacks a value that the column fixes. The row of a forced event shows its own label only for its own pair, and fillers otherwise, except where a proof says more.

**`one_forced` (case 1).** Suppose some label r uses no forced side; if there is no forced side, any label will do. Rows and columns are indexed by labels. A cell holds the common label of its row and column, and r off the diagonal. In each plan r sits on a side that no other label then uses, so B alone separates r from the row's own label. If every label uses the only forced side, the earlier theorem `commonB_realize` applies.

**`one_home` (case 2).** Use one column per public pair (b,c). A row shows its label if the label has c at b, otherwise the filler. By default every label sits at its home, and C emits the value of the column. For a private request (u,b,c) only u moves, and C emits c at b in every column that u appears in. No filler and no label at home emits that private value, so D can still decode.

**`case_b` (case 3).** Let m be the label with a private value at every side it uses. If there is at most one forced side, `one_forced` applies. In each plan no other flexible label sits at the side of m. There are three kinds of column: one fixes a public value at every forced side, one belongs to an event and shows its label in that label's row and m elsewhere, and one belongs to a public value of m. In the first kind, a row shows its own label only if that label has the fixed value at every forced side. Such a label uses two forced sides, so unless it is requested it can sit at a forced side away from m. This removes the assumption, made in the earlier hand argument, that every side has a public value.

**`anchored` and `single_pivot` (case 4).** In `anchored`, each event i of a flexible label needs an *anchor*. This is a public pair (y,x) such that the label of i has x at y if it uses y, the pivot m has x at y if it uses y, and x is the value of i if i sits at y. Also, if z is the only public value at y and the only value of m there, every flexible label must have z at y. In each plan no other flexible label sits at the side of m. The column of an event fixes its anchor and is free elsewhere. It shows the event's label in its own row, and m or a filler in the other rows. For `single_pivot`, take two forced sides: one of them differs from the side of the event, and the shared public value there is an anchor. If m has a private value at every side it uses, `case_b` applies instead.

**`shared_plans`, `injective_sides` and `two_flexible` (case 5).** A side is *owned* if some label has a private value there, and one such label is fixed as its owner. The column of an event fixes a public value at every side that is not owned, and also the event's own value if that is public. For each flexible event, `shared_plans` assumes a plan in which flexible labels sent to the same owned side share a value there. That value is private if the owner is among them, and it is the requested value if the request is private at that side. In a column that leaves b free, the row of a forced event at b copies the row of the owner of b. `injective_sides` is the case where different flexible labels never meet at an owned side. With two flexible labels, one can always avoid the side of the other, which gives `two_flexible`.

**`hub` and `hub_two`.** All flexible labels use a common forced side o. By default they all sit at o, and a plan moves at most one of them. `hub` assumes three more things. A label with a private value away from o has a public value at o. A label with a private value at o has a public value at every other forced side it uses. For each private request at o, the labels with private values there can emit pairwise different ones, the requested one included. Columns that fix a public value at o serve the label that moves. A label y with a private value at o also gets columns that fix public values away from o. They show y in every flexible row whose label has the fixed values at the forced sides y uses. In these columns different y emit different private values at o, and in the other columns the row's own label emits only public values at o, so D can decode. With at most two B values only the last assumption is needed (`hub_two`), because `case_b` and `one_forced` cover the rest.

**`one_private_label` and `disjoint_private` (case 7).** Both follow from `hub_two`, with at most two B values. If at most one flexible label has private values at o, or if no private value at o belongs to two flexible labels, the emitted private values are automatically different. The first result is used for case 6.

**`three_flexible` (case 6).** If some flexible label has a private value at every side it uses, `case_b` applies. If at one of the two sides at most one flexible label has private values, `one_private_label` applies. Otherwise two labels have private values at one side and two others at the other side. That makes four flexible labels, a contradiction.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean)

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
