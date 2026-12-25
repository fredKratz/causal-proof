---
id: C11STAR
type: claim
title: Sharp source bound for binary B stars in panel (e)
track: Interp B · Panel (e) support
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- Figure32a.Star.lower
- Figure32a.Star.upper
- Figure32a.Star.realizes
decl_hash: 80b442af6cc672a2
commit: 21884bfabd66fa5b6953751a95eb4a759e594aae
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# C11STAR: Sharp source bound for binary B stars in panel (e)

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

For an exact star table with distinct tips, its labels inject into W or into Z. With at least two labels and identity tips, Z indexed by labels and singleton W suffice. Fits implies Realizes E for lists of those events.

## Human-Readable Proof

**Star.Fits** fixes the panel (e) responses. For each label i the only events are (i,0,c₀,i) and (i,1,tip(i),i). Both occur. The tip map is injective for the lower bound. See [[CBBZ-boundary]] for the search that led here.

**Star.lower, constant rows.** Suppose each U row has a constant A label over V. For each i choose a witness of its B=1 event and remember its W coordinate. Keeping U,W,Z and varying V preserves A and B. Thus C(1,v,w) equals tip(i) for every v. Two labels choosing the same W must have the same tip, hence are equal.

**Star.lower, varying row.** Fix a nonconstant row u and any column v. Choose another column with a different label j. At a Z coordinate where j can emit zero, the cell at v must emit one for every W. Otherwise D sees the same (u,z,0,c₀) for two labels. Therefore C(1,v,w) equals the tip of the label at v for every w. Any other row at v can emit one for some w,z, forcing that same label. All rows agree. Every label now occurs in u. Choose its zero witness Z. The decoder at (u,Z,0,c₀) returns that label, proving injectivity into Z.

**Star.upper.** With at least two labels and identity tips use singleton U,W and label sets for V,Z. Let A=V. Emit zero exactly when V=Z. On zero, C=c₀ and D=Z. On one, C=V and D=C. Both outcomes occur for each label by choosing an equal or unequal Z.

**Star.realizes** uses RowSplit.realizes to turn any fitting table into Realizes E for a list with exactly those events. The lower theorem quantifies over explicit response tables, with no claim that arbitrary supports have this shape. For n distinct labels this family needs max(|W|,|Z|) at least n, attained by the identity construction. This settles a source bound, leaving the general binary B construction open.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `21884bf`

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
- Codex GPT gpt-1 · 21884bf · proof/c11-row-boundary · [[C11STAR-sharp-source-bound-for-binary-b-stars-in-panel-e]] · C11 remains open.
Exact namespace from the reviewed candidate commit is in [[C11STAR-source]].
Independent review [PR 47](https://github.com/fredKratz/causal-proof/pull/47).
