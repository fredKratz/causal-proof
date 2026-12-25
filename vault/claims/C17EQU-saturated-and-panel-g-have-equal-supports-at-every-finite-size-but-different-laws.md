---
id: C17EQU
type: claim
title: Saturated and panel (g) have equal supports at every finite size but different
  laws
track: Conjecture 3 · equality
polarity: refutes
problem: '[[_Problem]]'
status: gate2_pass
depends_on:
- '[[C17]]'
- '[[C18]]'
- '[[C17EQ]]'
lean_file: Figure32a.lean
lean_decls:
- Figure32a.Equality.panelGSat
- Figure32a.Equality.suppEq_saturated_panelG
- Figure32a.Equality.not_interpBEq
- Figure32a.Equality.not_interpB_sat
- Figure32a.Equality.rat_instance
decl_hash: 80b442af6cc672a2
commit: 1376a1ded415af512644c294638fa601779abb22
axioms:
- Classical.choice
- Quot.sound
- propext
human_signoff: false
---
# C17EQU: Saturated and panel (g) have equal supports at every finite size but different laws

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

For probabilities in any ordered field and finite sources: the saturated model (one hidden cause of A, B, C, D) and panel (g) have the same supports at every tuple of finite alphabets, and their laws differ at sizes (3,2,3,3). So for this pair, equal supports at all finite sizes do not imply equal laws, and inclusion of supports at all finite sizes does not imply inclusion of laws. No hypothesis on C17 remains. Nothing is claimed about all-binary variables.

## Human-Readable Proof

Lean names are in `Figure32a`, at commit `1376a1d`. Panel (g) is Figure 7.2(g) of arXiv:2502.07891v3. It has arrows A→B, B→C, B→D, C→D and independent latents U (read by A and D), V (read by A and C) and W (read by B, C and D). Each node also has a private error. The saturated model has one hidden cause of all four variables. Sources are finite, and probabilities lie in an ordered field K.

**1. Supports as finite tables** (`PanelGCases.every_finite_support`, claim C17). For every nonempty finite set S of outcomes there are a number m and response functions with the arrows and latents of panel (g), with U, V and W each ranging over `Fin m`. As (U,V,W) runs over all triples, the outputs are exactly the members of S. This step has no probabilities.

**2. Positive weights** (`Equality.panelG_law_pos`, `Equality.panelGSat`). Give every value of U, V and W positive weight, choose the three independently, and make the private errors constant. An outcome of a panel (g) mechanism has positive probability exactly when some choice of source values, each of positive weight, produces it (`panelG_law_pos`). All values now have positive weight, so the support of the law is the set of outputs in step 1, which is S. Hence every nonempty support on finite alphabets is a support of panel (g) (`panelGSat`).

**3. Equal supports** (`Equality.suppEq_saturated_panelG`). The support of any law is nonempty, so by step 2 every saturated support is a panel (g) support (`Equality.saturated_supp_nonempty`). Conversely, a panel (g) support S is nonempty, and a hidden cause that takes each member of S with positive probability gives S in the saturated model (`Equality.panelG_supp_nonempty`, `Equality.nonempty_supp_saturated`). So the two models have the same supports at every tuple of finite alphabets.

**4. A law that separates them** (`Refute.star`, sizes (3,2,3,3)). Let A be uniform on three labels and B an independent fair coin. Put (C,D) = (0,A) if B = 0 and (C,D) = (A,0) if B = 1. This law is uniform on six outcomes, so one hidden cause with six equally likely values produces it (`Equality.star_in_saturated`).

Panel (g) cannot produce it (`Refute.star_excluded`). Suppose it does, and include the private errors in U, V and W. Since W is independent of (U,V), each label x has probability 1/3 and has B = 0 for half of the weight of W. Only source values of positive weight are used below.

- If labels x ≠ y both occur for one value of U, no w gives B = 0 for both. Otherwise C = 0 in both cases, so D sees the same inputs and cannot equal both x and y.
- If x ≠ y both occur for one value of V, no w gives B = 1 for both. Otherwise C sees the same inputs and cannot equal both x and y.
- One of these two cases holds for every pair (`Refute.share`). If neither did, let p be the probability of the values of U that can give x, and q the same for V. Then x has probability at most pq and y at most (1−p)(1−q). Both bounds would have to be at least 1/3, which is impossible for p and q in [0,1].
- So for each pair, B = 0 for both labels has probability 0, or B = 1 for both has probability 0. Each label has B = 0 with probability 1/2, so the two B values differ with probability 1. Three binary values cannot differ pairwise, a contradiction (`Refute.no_plan`).

So the laws of the two models differ at sizes (3,2,3,3) (`Equality.saturated_law_ne_panelG`).

**5. The two readings over all finite alphabets.**

- Equality: "equal supports at every finite alphabet tuple imply equal laws at every such tuple" is false for this pair, by steps 3 and 4 (`Equality.not_interpBEq`).
- Inclusion: "if every saturated support is a panel (g) support at every finite alphabet tuple, then every saturated law is a panel (g) law at every such tuple" is false, by steps 2 and 4 (`Equality.not_interpB_sat`).
- `Equality.rat_instance` collects the equal supports, the different laws and both negations for rational probabilities.

**Comparison with the paper.** A separate reading by a fresh agent, which did not compile the Lean, compared these definitions with arXiv:2502.07891v3. It found that the inclusion reading is the contrapositive of Conjecture 3 as printed, and that the equality reading is a consequence of the conjecture, not its wording.

**Limits.**

- Nothing is claimed when all four variables are binary, or that (3,2,3,3) is the smallest separating size.
- Lean covers finite sources only. An argument that `star` is also excluded with infinite sources exists, but only by hand.
- The theorems are stated for every ordered field in Lean's sense. The file instantiates them only at `Rat`, not at the real numbers.
- No single named theorem states the reading at one fixed alphabet tuple. It follows from steps 3 and 4.
- Nothing here is human signed off.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `1376a1d`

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
