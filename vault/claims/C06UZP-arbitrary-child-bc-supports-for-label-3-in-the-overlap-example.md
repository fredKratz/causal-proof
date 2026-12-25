---
id: C06UZP
type: claim
title: Arbitrary child BC supports for label 3 in the overlap example
track: Interp B · Panel (e)
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- good
- reaches
- prescribed_realizes
decl_hash: 2be73feda7492fee
commit: 89cab8547ad2e3c364167e6e6fa295cec59cbcc7
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# C06UZP: Arbitrary child BC supports for label 3 in the overlap example

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

In the 14-event example replace label 3 by any finite family with arbitrary nonempty subsets of {(0,0),(1,0),(1,1)} covering the original pairs. Retain every other label and allow arbitrary D given ABC.

## Human-Readable Proof

- Author · Codex GPT · 2026-12-21 · `89cab85` on proof/e-prescribed · L-a9548915 · Local CI, kernel replay, build and negative tests passed. Figure32a.Prescribed.good uses propext and Quot.sound. reaches and prescribed_realizes also use Classical.choice. Independent review pending.

Depends on [[C06UZR-refine-recoverable-a-labels-in-e]] and [[C06UZS-refine-labels-with-distinct-bc-supports-in-e]]. See [[C06UZP-prescribed]] for the enumeration.


Write P=(0,0), Q=(1,0), R=(1,1). Keep exactly the seven other ABC supports from the 14-event example. Replace label 3 by any finite family of distinct children. Give each child any nonempty subset of {P,Q,R}, including a singleton or a repeated subset. Require the union to cover the original three pairs for an exact refinement. The scratch theorem actually uses only the existence of an R witness. D can take any supported set of values at each allowed ABC. The target is a finite list with precisely this ABC image. This does not treat arbitrary parent alphabets, simultaneous refinements of the other labels, or probability weights.

## Construction

Choose a child h supporting R. Take one U row per child plus three core rows. W is constant. V chooses one of five columns. Z requests a label or requests none. A is the table entry.

| U | normal | extra | sixC | special | last |
|---|---|---|---|---|---|
| base | 1 | 0 | 6 | 5 | 5 |
| second | 2 | h | 6 | 2 | 7 |
| fourth | 4 | h | 6 | 5 | 5 |
| child i | i if Q is allowed or P is the only pair, otherwise 1 | i if R is allowed or P is the only pair, otherwise h | 6 | 5 | 5 |
| C if B=0 | 0 | 0 | 0 | 1 | 1 |
| C if B=1 | 0 | 1 | 2 | 0 | 3 |

Forced labels send their only B. A flexible label sends 0 exactly when Z requests it. Thus the child can use a requested switch on either ordinary column without creating a forbidden Q or R. The substitute 1 is forced to Q. The substitute h always permits R, and can switch to P only when P is also permitted.

## Why D can decode A

* On (0,0), base means 0. A P-only child row means that child, since it fills both first columns. In every other row the output must be the flexible label requested by Z.
* On (0,1), the second row yields 7 if it is requested, otherwise 2. All other rows yield 5.
* On (1,0), use the normal entry for that U. The only possible ambiguity is special, where B=1 requires the second row and the same label 2. On (1,1) use the extra entry. The remaining pairs (1,2) and (1,3) identify 6 and 7.
* To hit any child's Q or R, use its own row and corresponding column with no request. For P, request the child in extra if R is available, otherwise normal. P-only children work in either. The seven core labels retain their witnesses.

Figure32a.Prescribed.good certifies safety and decoding. reaches constructs witnesses for all allowed pairs. prescribed_realizes applies RowSplit.realizes for D=A and then Refine.lift_support with identity label maps to select any allowed D variant using U. It requires no equality between the children's BC supports.

## Finite cross-check

The independent Python enumeration checked 109 covering sets of distinct support types (40,810 source inputs). For ordered families of size one through five it checked 1, 25, 265, 2,161, 16,081 covering assignments, respectively, totaling 18,533 families and 8,636,150 inputs. Those two counts overlap. The parametric Lean argument has no bound on the number of children.

### Red-Team Critique (`DRIFT-ORPHAN-C06UZP` · Strategist · Gemini Neon · `L-79e22815`)

1. **Closes root conjecture?** **No.** Replacing label 3 inside one hardcoded 14-event binary-$B$ witness (`OverlapUZ.target`) proves neither general binary-$B$ saturation, nor non-binary-$B$ support saturation, nor any probabilistic exclusion.
2. **Weak side-case / tangent?** **Yes — prune.** This is the 4th consecutive refinement (`C06UZ` → `C06UZR` → `C06UZS` → `C06UZP`) of a single fixed 14-event example, disconnected (`depends_on: []`) from the Claim DAG.
3. **Shortest path back to the main goal:** **Prune `C06UZP`** and redirect author effort to:
   - **P1 (`C06`/`C08`):** Certify Claude's `IV-3` binary obstruction (`TV = 1.709e-2` for `(a),(e),(f)` vs `1e-10` for `(g), sat`) via exact rational LP/inflation and formalize in Lean.
   - **P2 (`C09`/`C10`):** Time-boxed non-binary-$B$ `D=A` SAT probe on `(e)` and `(f)`, followed (if no separator appears) by a *general* all-cardinality support-inclusion proof ($S_c(g) \subseteq S_c(f)$ or $S_c(\text{sat}) \subseteq S_c(e)$) plus the `C10` Definition 5 bridge.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `89cab85`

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

