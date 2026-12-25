---
id: CBBZ
type: claim
title: Binary W and Z via compatible rows
track: Interp B · Panel (e)
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on:
- '[[CBB5]]'
lean_file: Figure32a.lean
lean_decls:
- rows_iff
- compatible_realizes
- restrict_columns
- binary_recipe
decl_hash: 77a5a6fc59aaa7eb
commit: 0b4aa52f7ff822402f0b353e76fcd2e40b8e6210
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# CBBZ: Binary W and Z via compatible rows

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Construct E supports from binary W,Z response schedules and compatible rows. Apply to the 106 computational witnesses and identify what is uniform.

## Human-Readable Proof

> Write the mathematical argument here. Each paragraph should name the Lean declaration it corresponds to so Gate 2 reviewers can verify prose-vs-Lean fidelity.

- Author · Codex GPT · 2026-12-21 · `0b4aa52` · L-9bf09cd0 · Local CI, build, replay, negative tests and direct reports passed. Independent review pending.

### A construction from compatible rows

Fix response functions B=side(A,W,Z) and C=emit(B,V,W). For a candidate U row, assign one A label to each V column. For every cell enumerate the four input pairs WZ=00,01,10,11 when both are binary.

1. Safety requires each resulting ABC triple to belong to the desired support. At fixed U a label can be decoded by D precisely when its observed signatures (Z,B,C) never also occur for a different label. Compare cells across different V and W, including different W in the same row. This is Figure32a.Compatible.CompatibleRow.
2. Figure32a.Compatible.rows_iff proves both directions for fixed response functions and unrestricted U. Any decoder forbids collisions. Conversely use the compatible rows themselves as U states. For each observed signature choose its unique label, using an arbitrary default on unreachable inputs. Each target triple can have a different witness row. This construction works because D sees U. It does not have to decode across rows.
3. Figure32a.Compatible.restrict_columns keeps just the column witnessing each event, so n event indices always suffice for V if any such model exists. In a finite search it suffices to keep one witness row per target triple as well. Deleting unused rows and columns never creates a collision.
4. Figure32a.Compatible.compatible_realizes turns coverage into a panel E model with D=A using RowSplit.realizes. Refine.lift_support can then supply every prescribed D variant via the U selector. Binary W and Z here describe the D=A schedule. The generic conversion through ProfileTest may reindex sources and does not assert a cardinality bound for the final lifted representation.

### Two schedules

Read each word in WZ order 00,01,10,11. A bit is the B output. The forced roles are 0000 and 1111. Assign the other three roles to flexible labels as appropriate.

| Schedule | First | Second | Third | Patterns assigned |
|---|---|---|---|---|
| One | 1000 | 0100 | 0010 | 100 |
| Two | 1000 | 0110 | 0101 | 6 |

Schedule one assigns a separate switch to each flexible label. In schedule two the first role keeps its switch, the second uses W xor Z and the third copies Z. Figure32a.Compatible.binary_recipe uses either schedule with any role assignment and compatible rows. Which C columns and rows to use still depends on the support.

For the first pattern, consider the row with A labels 2,3,4. Its B=0 outputs have C values 0,1,2 respectively. Its B=1 outputs give (Z,C)=(0,0),(1,0),(0,1) respectively. Thus D can always recover A here, even though labels 2 and 3 share (B,C)=(1,0). The other rows are checked independently.

### Search procedure

A C column is four entries, C(0,0), C(0,1), C(1,0), C(1,1), where the two arguments are B,W. With three p outputs and two q outputs there are 36 possibilities. Try sets of at most four columns and permutations of the flexible roles. Delete unsafe choices of A from each column. Extend a row one cell at a time, rejecting a collision as soon as it occurs. Keep rows that contribute a new triple until the union is exact. This found witnesses for all 106 enumerated cases, with 8,336 input tuples before padding shorter rows. It is not a proof that either schedule suffices for all binary B supports or that the schedules are minimal.

[[CBBZ-certificates]] contains the separate Lean certificate artifact. In the scratch check all 106 Covers proofs used only propext and Quot.sound. These are explicit instances. The enumeration of all candidates and any minimality claim are outside the formal result. The commit contains the general proof and schedules, independent of the generated data.


~~~text
'Figure32a.Compatible.rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.Compatible.compatible_realizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Figure32a.Compatible.restrict_columns' depends on axioms: [Classical.choice]
'Figure32a.Compatible.binary_recipe' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `0b4aa52`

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

- Renewed author lease L-ed81d490 for submission of 0b4aa52 after L-9bf09cd0 expired.

See [[CBBZ-boundary]] for the twelve-event test. Binary W,Z fail computationally even with unrestricted U,V. Growing Z to three works here. The general compatible-row theorem remains applicable.
Independent review [PR 48](https://github.com/fredKratz/causal-proof/pull/48). Proof reapplied unchanged at 879bbdd.
