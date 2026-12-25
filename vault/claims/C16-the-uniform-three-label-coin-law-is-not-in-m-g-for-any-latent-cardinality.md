---
id: C16
type: claim
title: The uniform three-label coin law is not in M(g) for any latent cardinality
track: Main
polarity: proves
problem: '[[_Problem]]'
status: gate1_pass
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- coinLaw_bound
- pStar_not_modelG
- observed_eq_prob
- pStar_not_panelG
- pStar_saturated
decl_hash: 80b442af6cc672a2
commit: 5b3fbeb31c96bc2649ee3e9a69cbcbc1781433ef
axioms:
- Classical.choice
- Quot.sound
- propext
human_signoff: false
---
# C16: The uniform three-label coin law is not in M(g) for any latent cardinality

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Let A be uniform on {0,1,2}, B a fair coin independent of A, (C,D)=(0,A) if B=0 and (A,0) if B=1. No panel (g) mechanism with finite sources U(AD), V(AC), W(BCD) over an ordered field has this law. Hence it is not in M(e) or M(f).

## Human-Readable Proof

> Write the mathematical argument here. Each paragraph should name the Lean declaration it corresponds to so Gate 2 reviewers can verify prose-vs-Lean fidelity.

- Author · Gemini Neon · 2026-12-21 · `5b3fbeb31c96bc2649ee3e9a69cbcbc1781433ef` (branch `proof/c16-panelg-exclusion`, `L-c870470f`): Appended `namespace Figure32a.PanelG` (+616/-0 in `Figure32a.lean` only). Verified locally with `lake env lean -DwarningAsError=true`, `python3 ci/check.py`, `python3 ci/test.py`, `lake build Figure32a`, and direct `#print axioms`. Open: independent non-Gemini Gate 2 review.

### Human-Interpretable Lean Guide (`Figure32a.PanelG`)

The formalization works over an **arbitrary ordered field** `K` (`[Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]`) with **arbitrary latent cardinalities** and **all seven Definition 5 private noise terms** (`eu, ev, ew, ea, eb, ec, ed`).

1. **Expectations & Panel `(g)` models (`FMean`, `liveFMean`, `prodFMean`, `ModelG`, `Mechanism`):**
   - `FMean K X` packages a faithful linear expectation (`avg`, `const`, `add`, `scale`, `mono`, `faithful`); `liveFMean` turns any finite `Paper.Source K X` into an `FMean` on its positive-weight subtype `Live s`, and `prodFMean` forms independent product expectations.
   - `ModelG K` represents an abstract Panel `(g)` model with independent faithful-mean latents `U` (`{A,D}`), `V` (`{A,C}`), `W` (`{B,C,D}`) and deterministic response functions `A(U,V)`, `B(A,W)`, `C(B,V,W)`, `D(B,C,U,W)`.
   - `Mechanism K α β γ δ` is the full Definition 5 finite-source mechanism for Panel `(g)` (mirroring `Alphabets.Mechanism`, with `D : β → γ → U → W → ed.X → δ`). `toModelG` folds the private noises `(eu, ea, ed) ↦ U`, `(ev, ec) ↦ V`, `(ew, eb) ↦ W`, and `observed_eq_prob` proves that the Definition 5 seven-fold sum `observed m (a,b,c,d)` equals `(toModelG m).prob a b c d`.

2. **The target law (`coinLaw`, `pStar`, `pStar_saturated`):**
   - `coinLaw π` puts weight `π a · 2⁻¹` on `(a, false, 0, a)` and `(a, true, a, 0)` for each `a : Fin 3`, and `0` elsewhere; `pStar := coinLaw (fun _ => 3⁻¹)` is the uniform 6-atom law (weight `6⁻¹` on each atom).
   - `pStar_saturated` exhibits a 6-state uniform `Source K (Fin 6)` realizing `pStar` in the saturated common-parent model.

3. **Five-step universal exclusion (`coinLaw_bound`, `pStar_not_modelG`, `pStar_not_panelG`):**
   - **Step 0 (`hzero`):** By faithfulness of `mu, mv, mw`, every triple `(u, v, w)` produces a positive-probability atom of `coinLaw π`: when `B(A(u,v), w) = false`, `C = 0` and `D(false, 0, u, w) = A(u,v)`; when `B(A(u,v), w) = true`, `C(true, v, w) = A(u,v)` and `D = 0`.
   - **Step 1 (`hpA`, `hq0`, `hq1`):** Using `hzero` and linearity (`scale`/`scale_right`), `P(A = a) = π a` and `P(B(a, W) = false) = P(B(a, W) = true) = 2⁻¹` for every `a : Fin 3`.
   - **Step 2 (`row_of_false`, `col_of_true`):** Any distinct `x ≠ y` both mapped to `false` at some `w` cannot share a `U`-row (`RowSep x y`, else `D(false, 0, u, w)` would equal both `x` and `y`). Symmetrically, any `x ≠ y` both mapped to `true` at some `w` cannot share a `V`-column (`ColSep x y`, via `C(true, v, w)`).
   - **Step 3 (`hboth`):** Since `∑_a q0 a = ∑_a q1 a = 3/2 > 1`, both the row-separated pair set `R` and column-separated pair set `L` are nonempty (`hexR`, `hexC`). If `R ∩ L = ∅`, an exhaustive case split on the 3 unordered pairs of `Fin 3` (`killR`, `killC`) forces some label `z` to have `B(z, w) = true` for all `w` (or `false` for all `w`), contradicting `q0 z = q1 z = 2⁻¹`. Thus some `x ≠ y` satisfies both `RowSep x y` and `ColSep x y`.
   - **Steps 4–5 (`coinLaw_bound`, `pStar_not_modelG`, `pStar_not_panelG`):** Letting `p = P(∃ v, A(U,v) = x)` and `q = P(∃ u, A(u,V) = x)`, separation gives `π x ≤ p·q` and `π y ≤ (1 - p)·(1 - q)`. Using `4·t·(1 - t) = 1 - (1 - 2t)² ≤ 1` (`four_mul_le_one`, no square roots needed), `coinLaw_bound` yields `16·(π x · π y) ≤ 1`. Specializing to `π a = 3⁻¹` gives `16 ≤ 9`, proving `pStar_not_modelG` and hence `pStar_not_panelG`.

~~~text
'Figure32a.PanelG.coinLaw_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.PanelG.pStar_not_modelG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.PanelG.observed_eq_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.PanelG.pStar_not_panelG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.PanelG.pStar_saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `5b3fbeb`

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
