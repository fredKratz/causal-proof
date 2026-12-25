---
id: C17
type: claim
title: Panel (g) realizes every finite nonempty support at every cardinality
track: Main
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on: []
lean_file: Figure32a.lean
lean_decls:
- every_support
- every_finite_support
decl_hash: 80b442af6cc672a2
commit: 230bbd5e929f0013f67e09e9be4fb2241286cb4d
axioms:
- Classical.choice
- Quot.sound
- propext
human_signoff: false
---
# C17: Panel (g) realizes every finite nonempty support at every cardinality

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

For all finite alphabets, every nonempty support on (A,B,C,D) is the exact image of a panel (g) model with latents U(AD), V(AC), W(BCD).

## Human-Readable Proof

> Write the mathematical argument here. Each paragraph should name the Lean declaration it corresponds to so Gate 2 reviewers can verify prose-vs-Lean fidelity.

This argument concerns supports only: which outcomes have positive probability. It says nothing about which probability laws panel (g) can produce. Nothing here is human signed off. The Lean names below are in `Figure32a.PanelGCases`, in `Figure32a.lean` at commit `230bbd5e929f0013f67e09e9be4fb2241286cb4d`.

**From a table to panel (g)** (`table_test`, `table_realizes`). Let $T$ be the set of triples $(a,b,c)$ that occur in the support $S$. Call the values of A *labels*. Suppose we have a table with a label in each cell, and a set of plans, where a plan $w$ gives every label a side $B_w(a)$ and gives every side $b$ and column $v$ an output $C_w(b,v)$. The same table serves all plans. Assume three things.

1. *Legal.* If a cell in column $v$ shows $a$, then $(a,B_w(a),C_w(B_w(a),v))\in T$ for every plan $w$.
2. *Decodable.* Within one plan and one row, two cells with the same $(b,c)$ show the same label.
3. *Covering.* Every triple of $T$ occurs for some plan, row and column.

Then panel (g) realizes $S$. Take U to be the row, V the column and W the plan. A reads U and V. B reads A and W. C reads B, V and W. D reads B, C, U and W, so by 2 it knows the label $a$, and it outputs a value $d$ with $(a,b,c,d)\in S$. To reach every $d$, W also carries a requested event, and D uses its value of $d$ whenever the triple is the requested one. It remains to build a table for every finite nonempty $T$.

**Definitions** (`forced`, `flex`, `Uses`, `Public`, `Com`, `TightAt`). Write $S_b(u)$ for the set of values that $u$ accepts at $b$. The label $u$ *uses* $b$ if $S_b(u)\neq\emptyset$. It is *forced* at $b$ if $b$ is the only side it uses, and *flexible* if it uses at least two sides. The set $P_b$ of *public* values at $b$ consists of the values accepted there by labels forced at $b$. For $k\in P_b$ let $f_b(k)$ be one chosen label forced at $b$ that accepts $k$.

**Home side** (`home_side`). Choose a side $h$ that occurs in $T$ and has the largest number of public values. If there are no public values at all, there are no forced labels, and any side that occurs is used by a flexible label. For each $b\neq h$ with $P_b\neq\emptyset$ we have $|P_b|\le|P_h|$, so there is a map $\alpha_b$ from $P_h$ onto $P_b$. This is the only counting step.

Let $H$ be the flexible labels that use $h$, and $N$ those that do not. Let $D$ be the set of values that labels of $H$ accept at $h$ and that are not public there. For $d\in D$, the *holders* of $d$ are the labels that accept $d$ at $h$. They all lie in $H$. For $b\neq h$ let $\mathrm{Com}_b(d)$ be the set of values in $P_b$ that every holder of $d$ accepts at $b$. The side $b\neq h$ is *tight* for $d$ if $\mathrm{Com}_b(d)\neq\emptyset$ and $S_b(y)=\mathrm{Com}_b(d)$ for every holder $y$ of $d$.

**Columns** (`VCol`). Each column has a value $t$, emitted at $h$. At some sides $b\neq h$ it fixes a value $vec_b$. At the other sides it is *free*.

- $E_p$ for $p\in P_h$: $t=p$, and nothing is fixed.
- $K_p$ for $p\in P_h$: $t=p$, and $vec_b=\alpha_b(p)$ at every $b\neq h$ with $P_b\neq\emptyset$.
- For $d\in D$: $t=d$. Every tight side $b$ is fixed to a value of $\mathrm{Com}_b(d)$, with one column for each choice of these values. In addition, for each side $b\neq h$ that is not tight and each $k\in\mathrm{Com}_b(d)$, there are such columns that also fix $vec_b=k$.
- A guest column $X_g$ for each $g\in N$: nothing is fixed, and $t$ is one value $t_0$, taken from $P_h$ if $P_h\neq\emptyset$ and from $D$ otherwise. So $t_0$ is private only when there are no public values anywhere. In that case no side is tight and no row below has a filler pair.

**Rows** (`VRow`). Each row has at most one *filler pair* $\varphi=(b,k)$ with $b\neq h$ and $k\in P_b$.

- $R(u,t)$ for $u\in H$ and $t\in S_h(u)$. If $t$ is public and $u$ rejects $vec_b$ of $K_t$ at some side $b$ that it uses, let $\varphi=(b,vec_b)$ for one such $b$. If there are several, any one will do: it is enough that $K_t$ then does not show $u$. In all other cases there is no filler pair.
- $R(g)$ for $g\in N$, with no filler pair.
- $F(b,k)$ for $b\neq h$ and $k\in P_b$, with $\varphi=(b,k)$, and $F_0$ with no filler pair.

For each row and each $d\in D$ fix one *stand-in* $y(d)$. It is one choice for the whole row, not one per cell. If $\varphi=(b,k)$, take a holder of $d$ that does not accept $k$ at $b$ (it may not use $b$ at all), if there is one. Otherwise take a holder $y$ with $S_b(y)\not\subseteq\mathrm{Com}_b(d)$, if there is one. Otherwise, or if there is no $\varphi$, take any holder.

The cell of a row in a column with value $t$ is given by the first rule that applies.

1. In row $R(g)$ and column $X_g$: $g$.
2. If $\varphi=(b,k)$ and the column fixes $vec_b=k$: $f_b(k)$.
3. In a row $R(u,t)$ with this same $t$: $u$.
4. If $t$ is public: $f_h(t)$.
5. If $t=d$ is private: $y(d)$.

**Plans.** There is one plan for each requested triple $(m,b_0,k_0)$ of $T$. The label $m$ sits at $b_0$. All other labels of $H$ sit at $h$. All other labels of $N$ sit at some side other than $b_0$, which is possible because they use at least two. Forced labels have no choice. The outputs are as follows.

- At $h$: the value $t$ of the column.
- At a side fixed by the column: $vec_b$.
- At a free side $b$ of $X_g$ where $g$ sits: $k_0$ if $g=m$, otherwise some value of $S_b(g)$.
- At any other free side: this matters only for $b=b_0$ and $m\in H$. Emit $k_0$ if $t$ is public or $k_0\notin\mathrm{Com}_{b_0}(t)$. Otherwise emit a value of $S_{b_0}(m)$ outside $\mathrm{Com}_{b_0}(t)$ if there is one, and $k_0$ if not.
- Outputs at a side where no label of the column sits are arbitrary.

**Legality** (`every_support`, local step `entry`). At $h$ the labels $u$, $f_h(t)$ and $y(d)$ accept $t$ by construction. At a fixed side, $f_b(k)$ appears only where $vec_b=k$. In $K_t$ the label $u$ appears only if there is no filler pair, and then it accepts $vec_b$ at every side it uses. In a column of $d$ all fixed values are accepted by all holders. At a free side $b\neq h$ no $f_b(k)$ appears, because rule 2 needs $b$ to be fixed. The only labels that can sit there are $m$, and $g$ in the column $X_g$. If $g\neq m$ then $g$ avoids $b_0$, so $m$ and $g$ are never at the same side. Each therefore receives a value it accepts.

**Decoding** (`every_support`, the second goal after `table_realizes`). Fix a plan and a row. At $h$, a column with value $t$ emits $t$, and every cell of the row that shows a label at $h$ in a column of value $t$ shows the same one: $u$, $f_h(t)$ or $y(t)$. So the value determines the label.

At a side $b\neq h$ the row can show only $m$ (if $b=b_0$), $f_b(k)$ (if $\varphi=(b,k)$), and $g$ in the row $R(g)$. The row $R(g)$ has no filler pair, and $g$ avoids $b_0$ unless $g=m$. So the only possible clash is between $m\in H$ and $f_b(k)$, with $\varphi=(b,k)$ and $b=b_0$. We show that $m$ never emits $k$ there.

- If the row is $R(m,t)$, then $m$ rejects $k$ at $b$, by the choice of $\varphi$, and it only emits values it accepts.
- Otherwise $m$ appears only as a stand-in $y(d)$. If $m$ rejects $k$ at $b$, we are done.
- If $m$ accepts $k$, then by the choice of $y(d)$ every holder of $d$ accepts $k$ at $b$. Since also $k\in P_b$, we get $k\in\mathrm{Com}_b(d)$. In a column of $d$ that fixes $b$, rule 2 gives $vec_b\neq k$, and $m$ emits $vec_b$.
- In a column of $d$ that is free at $b$, the side $b$ is not tight. This also covers guest columns, since a filler pair exists only if there are public values, and then $t_0$ is public. Always $\mathrm{Com}_b(d)\subseteq S_b(y)$, so some holder $y$ has $S_b(y)\not\subseteq\mathrm{Com}_b(d)$, and $m$ was chosen to be such a holder. By the output rule $m$ then emits a value outside $\mathrm{Com}_b(d)$, which is not $k$.

**Coverage** (`every_support`, the third goal after `table_realizes`). Every triple of $T$ occurs.

- $(u,h,t)$ with $u\in H$: row $R(u,t)$, in $E_t$ if $t$ is public and in any column of $t$ if it is private.
- $(u,b,k)$ with $u\in H$ and $b\neq h$: use the plan of this triple. If $u$ accepts a public $p$ at $h$, then row $R(u,p)$ shows $u$ in $E_p$, which is free at $b$ and emits $k$. If not, $u$ is a holder of some $d$, and row $R(u,d)$ shows $u$ in every column of $d$. If $k\in\mathrm{Com}_b(d)$, some column of $d$ fixes $vec_b=k$. If $k\notin\mathrm{Com}_b(d)$, then $b$ is not tight, and a column of $d$ that is free at $b$ emits $k$.
- $(g,b,k)$ with $g\in N$: row $R(g)$ and column $X_g$, with the plan of this triple.
- $(f_b(k),b,k)$ with $b\neq h$: row $F(b,k)$ and a column $K_p$ with $\alpha_b(p)=k$, which exists because $\alpha_b$ is onto. $(f_h(p),h,p)$: row $F_0$ and column $E_p$.
- Any other forced triple $(f',b,k)$: use the same row with $f'$ chosen in place of $f_b(k)$. The arguments above hold for any choice of these forced labels.

This proves `every_support`: for any alphabets and any number $n$ of events, the support listed by $s$ is realized by panel (g). `every_finite_support` restates it for a nonempty set $S$ of assignments given by a finite list. It gives a model with three independent latents, each ranging over a finite set `Fin m`, wired as in panel (g), whose outputs are exactly the members of $S$. ∎

**Where the Lean proof is arranged differently.**

- `home_side` gives a map from the public values at $h$ onto those at $b$, as above. The first written version of this proof used an injection from $P_b$ into $P_h$ instead. Only the onto direction is needed.
- The first written version put an extra condition on rule 2 (the column is private, or it belongs to the row). Lean and the text above drop it. Both versions are valid.
- Lean does not list the rows and columns. `VRow` and `VCol` are the types of all rows and columns with the properties used above, and coverage picks the ones it needs. The choice of the forced labels $f_b(k)$ is part of a row, which replaces the last item of the coverage list.
- In Lean the home side is the side of some event. No separate choice is needed when there are no public values.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `230bbd5`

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
- Explorer · Codex GPT gpt-1 · 2026-12-21 · L-ec18502f · [[C17-mixed-labels]] · partial hand results and replay only. C17 remains open.
