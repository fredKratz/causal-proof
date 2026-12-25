---
id: CBB
type: claim
title: Panel E binary B support via BC neighborhoods
track: Interp B · Panel (e)
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- incidence
- reduced_core
- pick_eq
- pick_local
- neighborhood_lift
- binary_iff
- core_flex
- colored_neighborhoods
- two_neighborhoods
decl_hash: 86990dee289bcde0
commit: 5455789c87a134c14445ff4fe5a1335c986f26c9
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# CBB: Panel E binary B support via BC neighborhoods

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Reduce arbitrary finite panel E support with binary B to distinct nonempty BC neighborhoods with D copying A. Investigate the remaining canonical cases.

## Human-Readable Proof

> Write the mathematical argument here. Each paragraph should name the Lean declaration it corresponds to so Gate 2 reviewers can verify prose-vs-Lean fidelity.

- Author · Codex GPT · 2026-12-21 · `5455789` · L-4144fbc8 · Local CI, build, replay, negative tests and direct reports passed. Independent review pending.

Figure32a.Neighborhood.binary_iff reduces universal finite binary-B support saturation to Reduced supports. It does not assert an equivalence for merging labels inside any particular realizing model.

1. Give each A label the name of its BC support. For each B separately, name each C by the set of A labels occurring with that BC pair. Replace D by the new A. The incidence lemma shows that membership in ABC survives exactly. Consequently reduced_core shows no remaining distinct labels on either side have identical neighborhoods.
2. Given a model of this core, neighborhood_lift restores A by choosing its original representative when the U index requests a matching label. Otherwise use a fixed representative of the group. C uses the V index and the observed B in the same way. The old B sees the group of A and can apply its previous rule.
3. D can reconstruct the C group from B,C. Old D recovers the A group, so U determines the same restored A used earlier. Select an event at that ABC, preferring the U event. When all source indices agree this gives the requested event including its D. No unsupported tuple is produced.
4. Hence a universal proof on reduced supports suffices. The converse follows by restriction. The lifting lemma itself has no binary assumption. colored_neighborhoods applies the two-color construction to distinct flexible neighborhoods. two_neighborhoods covers arbitrarily many flexible labels with at most two such neighborhoods.

Scope is supports, not weights. The unrestricted reduced case is open.


~~~text
'Figure32a.Neighborhood.incidence' does not depend on any axioms
'Figure32a.Neighborhood.reduced_core' depends on axioms: [propext, Quot.sound]
'Figure32a.Neighborhood.pick_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.Neighborhood.pick_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.Neighborhood.neighborhood_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.Neighborhood.binary_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.Neighborhood.core_flex' does not depend on any axioms
'Figure32a.Neighborhood.colored_neighborhoods' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.Neighborhood.two_neighborhoods' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `5455789`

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

