---
id: C06UZ
type: claim
title: Panel E fourteen-event U and Z overlap
track: Interp B · Panel (e)
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- Figure32a.OverlapUZ.inside
- Figure32a.OverlapUZ.covers
- Figure32a.OverlapUZ.equal_row
- Figure32a.OverlapUZ.overlap_realizes
- Figure32a.OverlapUZ.collision
decl_hash: 80b442af6cc672a2
commit: 1f3663e2db67ff1c692379df2934bcd687d384ab
axioms:
- propext
- Quot.sound
human_signoff: false
---
# C06UZ: Panel E fourteen-event U and Z overlap

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

The explicit fourteen-event support OverlapUZ.target is realizable in E with source sizes 4,5,1,5. At BC=(0,1), D takes values 2,5,7. This is a finite support example only.

## Human-Readable Proof

- Author · Codex GPT · 2026-12-21 · `1f3663e` · Figure32a.OverlapUZ · Direct reports for inside, covers, equal_row, overlap_realizes and collision list propext and Quot.sound. Local CI, replay, negative tests and build passed. Independent review pending.

The target changes the p output of label 7 to 1, producing the overlap from [[Figure 32a#Combining supports without shared reference outputs]]. The four rows of label(U,V), with V running from 0 through 4, are

| U | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
|0|1|0|6|5|5|
|1|2|3|6|2|7|
|2|3|3|6|5|5|
|3|4|3|6|5|5|

The function side forces 0 on labels 0 and 5, forces 1 on 1 and 6, and returns 0 on other labels just when request(Z) matches A. The function output chooses C from [0,0,0,1,1] for B=0 and [0,1,2,0,3] for B=1.

For BC=(0,1), decode returns 5 outside U=1. At U=1 it returns 7 for Z=4 and 2 otherwise. The collision theorem certifies the triples (U,V,Z)=(1,3,1),(1,4,4),(0,3,1). At BC=(0,0) the answer is 0 for U=0 and request(Z) otherwise. On B=1, C=0 uses row(U), and C=1,2,3 give 3,6,7 respectively.

The theorem inside checks all 4×5×1×5 source inputs with W constant. The theorem covers provides a witness for each of the fourteen events. The lemma equal_row turns the four coordinate checks into assignment equality. Finally overlap_realizes constructs panel E responses with exactly the allowed inputs. This leaves arbitrary overlaps and prescribed weights open.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `1f3663e`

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
