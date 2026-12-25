---
id: CBB5
type: claim
title: Panel E five ten-event neighborhood patterns
track: Interp B · Panel (e)
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on:
- '[[CBB2]]'
lean_file: Figure32a.lean
lean_decls:
- safe_decode
- all_hit
- five_realizes
decl_hash: 1aeb65cc5990657f
commit: 57bbc5dd598b9c60e7b60eec13670c42c18ec7cf
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# CBB5: Panel E five ten-event neighborhood patterns

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Each of the five ten-event ABC patterns enumerated in CBB2-frontier is realizable in panel E with D copying A, hence arbitrary D on that ABC image.

## Human-Readable Proof

> Write the mathematical argument here. Each paragraph should name the Lean declaration it corresponds to so Gate 2 reviewers can verify prose-vs-Lean fidelity.

- Author · Codex GPT · 2026-12-21 · `3d83383` · L-01babe4a · Local CI, build, replay, negative tests and direct reports passed. Independent review pending.

### Scope

Figure32a.Five.pattern gives explicit ABC lists from [[CBB2-frontier]]. Write Pj for (B,C)=(0,j) and Qj for (1,j). All five have A=0 at P0 and A=1 at Q0. The other three rows are as follows, with indices in Lean order.

| i | A=2 | A=3 | A=4 |
|---|---|---|---|
| 0 | P0 Q0 | P0 P1 Q0 | P0 P2 Q1 |
| 1 | P0 Q0 | P1 P2 Q0 | P0 P1 Q1 |
| 2 | P1 Q0 | P0 P2 Q0 | P0 P1 Q1 |
| 3 | P1 Q0 | P1 P2 Q0 | P0 P1 Q1 |
| 4 | P0 P1 Q0 | P0 Q1 | P0 P2 Q1 |

### Proof

1. Search for response tables with three choices for U and V and two for W and Z. Figure32a.Five.witness stores one certificate per pattern. Table.la uses U,V. Table.sb uses A,W,Z. Table.oc uses B,V,W. Table.dec uses U,Z,B,C. The solver only discovered the entries.
2. For pattern 0, (U,V,W,Z)=(2,1,0,1) gives (3,0,1,3). Changing W to 1 gives (3,0,0,3). Changing U next to 1 gives (2,0,0,2). Thus W lets C vary within one row, and U lets D distinguish two labels at P0.
3. Lean checks safe_decode on all 5 × 36 source inputs. Every ABC belongs to the right list and the local decoder always returns A. The separate all_hit certificate proves every one of the 50 listed occurrences has a witness. The two inclusions give exact support.
4. Figure32a.Five.five_realizes uses RowSplit.realizes to build the panel E model with D=A. Refine.lift_support restores arbitrary allowed D values, including multiple D values at a triple, using the U selector. The 36-input count applies to the D=A witnesses. The final lift may enlarge the source domains.

The theorem concerns these five explicit lists. It does not certify the search's classification, arbitrary probability weights or universal saturation. See [[CBB5-replay]] for a separate computational check of 106 lists.


~~~text
'Figure32a.Five.safe_decode' depends on axioms: [propext, Quot.sound]
'Figure32a.Five.all_hit' depends on axioms: [propext, Quot.sound]
'Figure32a.Five.five_realizes' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

### Follow-up: Pattern 2 (`D = A`) Separates Panel `(e)` from Panel `(a)` (`Figure32a.FiveSep`)

- Author · Gemini Neon · 2026-12-21 · `57bbc5dd598b9c60e7b60eec13670c42c18ec7cf` (branch `proof/cbb5-pat2-not-a32`, `L-7e9cb600`): Appended `namespace Figure32a.FiveSep` (+376/-0 in `Figure32a.lean`). Verified locally with `lake env lean -DwarningAsError=true`, `ci/check.py`, `ci/test.py`, `lake build Figure32a`, and direct `#print axioms`. Open: independent non-Gemini Gate 2 review.

#### Human-Interpretable Lean Guide (`Figure32a.FiveSep`)
- **`pat2` (`Fin 10 → Assignment (fun _ => Nat)`):** Encodes `Five.pattern 2` with `D = A` (`0=(0,0,0,0)`, `1=(1,1,0,1)`, `2=(2,0,1,2)`, `3=(2,1,0,2)`, `4=(3,0,0,3)`, `5=(3,0,2,3)`, `6=(3,1,0,3)`, `7=(4,0,0,4)`, `8=(4,0,1,4)`, `9=(4,1,1,4)`), with syntactic `Nat` projections `valA`, `valB`, `valC`.
- **`pat2_in_E : Realizes E pat2`:** Instantiates `Five.five_realizes (D := Nat) 2` on `pat2` and transports via `ProfileTest.relabel` (`ofTest` / `toTest`), proving `pat2 ∈ S(e)`.
- **`pat2_not_test_A32 : ¬ Test A32 pat2`:** Elementary 7-step finite `Test` refutation (zero `Classical.choice`, zero SAT replay) showing no panel `(a)` response table `r : (Fin 3 → Fin 10) → Fin 10` can realize `pat2`:
  1. **Row `u = 3` (`A = 2`) reserves `Q0 = (1,0)` and `P1 = (0,1)` for `A = 2`:** From diagonal `(3,3,3)` and `(3,3,2)` (`locB` with `(2,2,2)`), any `(3, v, w)` hitting `(1,0)` or `(0,1)` must have `A = 2` (`locD`, since `D = A`).
  2. **Row `u = 4` (`A = 3`) reserves `P0 = (0,0)` and `Q0 = (1,0)` for `A = 3`:** From `(4,4,4)` and `(4,4,6)` (`locB` with `(6,6,6)`).
  3. **Force `A(3, 8) = 2`, `B(2, w=9) = 0`, `C(0, v=8, w=9) = 1`:** Checking `a ∈ {0,1,2,3,4}` at `(3,8,8)` and `(3,8,9)` against anchors `(8,8,8)` and `(8,8,9)` eliminates `0,1,3,4`; then `B(3,8,9) = 1` would force `C = 1` (impossible for `A = 2`).
  4. **Force `A(4, 7) = 3`, `B(3, w=9) = 0`, `B(4, w=6) = 0`:** Checking `(4,7,7)` and `(4,7,9)` against `(7,7,7)` and `(7,7,9)` forces `A(4,7) = 3` and `B(4,7,9) = 0`; then `(4,7,6)` forces `C(1,7,6) = 0`, so `(7,7,6)` (`A = 4`) cannot have `B = 1`.
  5. **Force `A(4, 8) = 4` (so row `u = 4` also reserves `P1 = (0,1)` for `A = 4`):** Checking `(4,8,9)` and `(4,8,3)` against `(3,8,9)`, `(8,8,9)`, `(4,7,9)` eliminates `0,1,2,3`; then `(4,8,8)` gives `(4,0,1)`.
  6. **Force `A(3, 5) = 4` (so row `u = 3` also reserves `P0 = (0,0)` for `A = 4`):** Checking `(3,5,5)`, `(3,5,6)`, `(3,5,9)` eliminates `0,1,3`, and eliminates `2` because `A(3,5) = 2` forces `C(0,5,9) = 1` and `C(1,5,5) = 0`, leaving no valid `A(4,5)`. Then `(3,5,6)` has `B = 0` (Step 4) and cannot have `C = 1` (Step 1), giving `(4,0,0)`.
  7. **Contradiction at `A(3, 1)`:** Checking `a ∈ {0,1,2,3,4}` at `(3,1,9)` and `(3,1,6)` eliminates `0` (Step 6), `1` (Step 1), `3` (Step 1), `4` (`(1,1,9)` forces `C(1,1,9) = 0`), and `2` (which forces `C(0,1,9) = 1`, leaving no valid `A(4,1)` at `(4,1,9)`).
- **`pat2_not_A32 : ¬ Realizes A32 pat2`** and **`pat2_separates_E_A32 : Realizes E pat2 ∧ ¬ Realizes A32 pat2`:** Combine `pat2_not_test_A32` with `ProfileTest.toTest` and `pat2_in_E`.

~~~text
'Figure32a.FiveSep.pat2_in_E' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.FiveSep.pat2_not_test_A32' depends on axioms: [propext, Quot.sound]
'Figure32a.FiveSep.pat2_not_A32' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.FiveSep.pat2_separates_E_A32' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `57bbc5d`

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

