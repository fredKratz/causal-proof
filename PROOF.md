# Conjecture 3 on causal structures with latent variables is false

This is the text of the [PDF](paper/Conjecture3-proof.pdf), with links to the Lean code that proves each step.

**Summary.** Maciel Ansanelli, Wolfe and Spekkens [1, version 3] conjecture that whenever one causal structure can produce a distribution that another cannot, it can also produce a *support* that the other cannot. We show that this fails for two structures on four visible variables: the structure with one hidden cause of everything, and the structure of their Figure 7.2(g). The two have the same supports at every choice of finite alphabets. At alphabet sizes (3, 2, 3, 3), however, there is a distribution that only the first can produce. C. Blaschke’s preprint [2] of 3 December 2026 states the same result; what this note adds is a proof checked in Lean.

## 1. The result

All variables are finite. A causal structure *realizes* a distribution of its visible variables if there are independent hidden variables, an independent private error at each visible node, and a function at each node that computes its value from its parents, its hidden causes and its error, such that the visible values have that distribution. A *support* of the structure is the set of outcomes with positive probability in some distribution it realizes.

![The saturated structure and panel (g)](paper/graphs.svg)

- **Saturated structure.** One hidden cause $`L`$ of all four visible variables $`A, B, C, D`$. It realizes every distribution: let $`L`$ be the outcome itself.
- **Panel (g).** Arrows $`A \to B`$, $`B \to C`$, $`B \to D`$, $`C \to D`$, and hidden causes $`U`$ of $`\{A, D\}`$, $`V`$ of $`\{A, C\}`$ and $`W`$ of $`\{B, C, D\}`$.

In panel (g) the private errors can be dropped: move those of $`A`$ and $`D`$ into $`U`$, that of $`C`$ into $`V`$ and that of $`B`$ into $`W`$. The structure then says

  $`A = a(U, V)`$,   $`B = b(A, W)`$,   $`C = c(B, V, W)`$,   $`D = d(B, C, U, W)`$,    with $`U, V, W`$ independent.  (1)

> **Theorem 1.** (a) For all finite alphabets, every nonempty set of outcomes is a support of panel (g). So panel (g) and the saturated structure have the same supports. (b) The following distribution, which we call $`\star`$, is not realized by panel (g): $`A`$ is uniform on $`\{0, 1, 2\}`$, $`B`$ is an independent fair coin, and
>
>   $`(C, D) = (0, A)`$ if $`B = 0`$,    $`(C, D) = (A, 0)`$ if $`B = 1`$.  (2)

> **Corollary 2.** Conjecture 3 of [1] is false. It remains false if inclusion is replaced by equality, that is, structures with the same supports at all finite alphabets need not realize the same distributions. It also fails at the single choice of alphabet sizes (3, 2, 3, 3).

*Proof.* Conjecture 3 says: if some distribution is realized by $`G`$ and not by $`G'`$, then some support is realized by $`G`$ and not by $`G'`$. Take $`G`$ saturated and $`G'`$ panel (g). By (b), $`\star`$ is realized by $`G`$ and not by $`G'`$. By (a), no support separates them, at any alphabet sizes. ∎

Section 2 proves (b). Sections 3 and 4 prove (a), which is the longer part.

> **Lean:** [`PanelG`](Conjecture3Reduced.lean#L326), [`panelG`](Conjecture3Reduced.lean#L363), [`saturated`](Conjecture3Reduced.lean#L319), [`same_supports`](Conjecture3Reduced.lean#L1594), [`conjecture3_false`](Conjecture3Reduced.lean#L1602), [`equality_reading_false`](Conjecture3Reduced.lean#L1610), [`single_size_false`](Conjecture3Reduced.lean#L1617).

## 2. Panel (g) does not realize $`\star`$

Suppose it does, in the form (1), and drop all values of $`U, V, W`$ of probability zero. Every remaining combination $`(u, v, w)`$ then gives an outcome that satisfies (2). Write $`b_x(w) = b(x, w)`$ for $`x \in \{0, 1, 2\}`$.

**Step 1: each $`b_x(W)`$ is a fair coin.** $`W`$ is independent of $`(U, V)`$, and hence of $`A`$, so

  $`1/6 = P(A = x, B = 0) = P(A = x) \cdot  P(b_x(W) = 0) = 1/3 \cdot  P(b_x(W) = 0)`$.

**Step 2: any two values of $`A`$ share a row or a column.** View $`a(u, v)`$ as a table with rows $`u`$ and columns $`v`$. We claim that for $`x \neq y`$ there is a row, or a column, containing both $`x`$ and $`y`$. Suppose not. Let $`F`$ be the set of rows containing $`x`$, and $`G`$ the set of columns containing $`x`$. All entries $`x`$ lie in $`F \times G`$. No entry $`y`$ lies in a row of $`F`$ or in a column of $`G`$. With $`p = P(U \in F)`$ and $`q = P(V \in G)`$, independence gives

  $`1/3 \le p q`$   and   $`1/3 \le (1 - p)(1 - q)`$.

If $`p + q \le 1`$ then $`p q \le 1/4`$. Otherwise $`(1 - p) + (1 - q) \lt 1`$ and $`(1 - p)(1 - q) \le 1/4`$. Both are contradictions.

**Step 3: for $`x \neq y`$, $`b_x(W) \neq b_y(W)`$ with probability one.**

- *Shared row:* $`a(u, v) = x`$ and $`a(u, v') = y`$. If $`b_x(w) = b_y(w) = 0`$ for some $`w`$, then by (2) both $`(u, v, w)`$ and $`(u, v', w)`$ give $`C = 0`$. So $`D = d(0, 0, u, w)`$ in both cases, although by (2) it must be $`x`$ in one and $`y`$ in the other. Hence $`b_x`$ and $`b_y`$ are never both 0.
- *Shared column:* $`a(u, v) = x`$ and $`a(u', v) = y`$. If $`b_x(w) = b_y(w) = 1`$, then $`C = c(1, v, w)`$ in both cases, although it must be $`x`$ in one and $`y`$ in the other. Hence $`b_x`$ and $`b_y`$ are never both 1.

By Step 1 the events $`b_x(W) = 0`$ and $`b_y(W) = 0`$ each have probability 1/2. In the first case they are disjoint, so exactly one of them occurs with probability one. In the second case the same holds for the events $`b_x(W) = 1`$ and $`b_y(W) = 1`$.

**Step 4.** So with probability one, $`b_0(W), b_1(W), b_2(W)`$ are pairwise different. They take only two values, a contradiction. This proves Theorem 1(b). ∎

**Remark (infinite hidden variables).** Finiteness of $`U, V, W`$ is not needed here. Replace “contains $`x`$” by “contains $`x`$ with positive probability”, and “shares a row” by “a set of rows of positive probability contains both”; Fubini’s theorem then gives Steps 2 and 3 up to probability zero. This remark is not part of the Lean file.

**Remark (support and distribution really part here).** Panel (g) does realize the *support* of $`\star`$. Take two values each for $`U, V, W`$, with $`a(0,0) = a(1,1) = 0`$, $`a(0,1) = 1`$, $`a(1,0) = 2`$, and let $`W`$ choose $`(b_0, b_1, b_2)`$ from $`(1, 0, 0)`$ and $`(0, 1, 1)`$. Then $`C`$ and $`D`$ can be computed as (2) requires, and exactly the six outcomes of $`\star`$ occur. Only the probabilities cannot be matched.

> **Lean:** [`star`](Conjecture3Reduced.lean#L391), [`star_in_saturated`](Conjecture3Reduced.lean#L406), [`no_box`](Conjecture3Reduced.lean#L447), [`share`](Conjecture3Reduced.lean#L454), [`no_plan`](Conjecture3Reduced.lean#L508), [`star_excluded`](Conjecture3Reduced.lean#L549).

## 3. From supports to tables

Let $`S`$ be a nonempty finite set of outcomes $`(x, b, k, d)`$. We call values of $`A`$ *labels* and values of $`B`$ *sides*. Let $`T`$ be the set of all $`(x, b, k)`$ such that $`(x, b, k, d) \in S`$ for some $`d`$. If $`(x, b, k) \in T`$ we say that label $`x`$ *accepts* $`k`$ at side $`b`$.

> **Lemma 3.** Suppose there are finite sets of rows $`r`$, columns $`j`$ and plans $`\pi`$, and maps $`\mathrm{cell}(r, j)`$ to labels, $`\mathrm{side}(\pi, x)`$ to sides and $`\mathrm{out}(\pi, b, j)`$ to values of $`C`$, such that:
>
> - **Legality.** For all $`\pi, r, j`$, with $`x = \mathrm{cell}(r, j)`$ and $`b = \mathrm{side}(\pi, x)`$: label $`x`$ accepts $`\mathrm{out}(\pi, b, j)`$ at $`b`$.
> - **Decoding.** For fixed $`\pi`$ and $`r`$: if two columns give the same side and the same output, they have the same label in row $`r`$.
> - **Coverage.** Every $`(x, b, k) \in T`$ occurs: for some $`\pi, r, j`$ we have $`\mathrm{cell}(r, j) = x`$, $`\mathrm{side}(\pi, x) = b`$ and $`\mathrm{out}(\pi, b, j) = k`$.
>
> Then $`S`$ is a support of panel (g).

*Proof.* Let $`U`$ be a uniform row, $`V`$ a uniform column, and $`W`$ a uniform pair $`(\pi, \tau)`$ of a plan and a function $`\tau`$ that picks, for each $`(x, b, k) \in T`$, some $`d`$ with $`(x, b, k, d) \in S`$. Take these independent. Set $`A = \mathrm{cell}(U, V)`$, $`B = \mathrm{side}(\pi, A)`$ and $`C = \mathrm{out}(\pi, B, V)`$. Node $`D`$ knows $`B`$, $`C`$, the row and the plan, so by decoding it can recover $`A`$. It outputs $`\tau(A, B, C)`$. By legality every outcome lies in $`S`$. Given $`(x, b, k, d) \in S`$, coverage provides $`\pi, r, j`$, and some $`\tau`$ has $`\tau(x, b, k) = d`$, so the outcome has positive probability. ∎

> **Lean:** [`table_test`](Conjecture3Reduced.lean#L714), [`every_finite_support`](Conjecture3Reduced.lean#L1340).

It remains to build such a table for every nonempty finite $`T`$.

## 4. The table

### Definitions

Let $`S_b(x)`$ be the set of values that label $`x`$ accepts at side $`b`$. Label $`x`$ *uses* $`b`$ if this set is nonempty. A label is *forced* if it uses exactly one side, and *flexible* if it uses at least two.

- **Public values.** $`P_b`$ is the set of values accepted at $`b`$ by some label forced at $`b`$. For each $`k \in P_b`$ fix one such label $`f_b(k)`$.
- **Home side.** Let $`h`$ be a side with $`|P_h|`$ largest. If all $`P_b`$ are empty, then all labels are flexible, and we let $`h`$ be any side that some label uses.
- **Injections.** Since $`|P_b| \le |P_h|`$, fix an injection $`\sigma_b : P_b \to P_h`$ for each $`b \neq h`$.
- **Flexible labels.** $`H`$ is the set of flexible labels that use $`h`$, and $`N`$ the set of those that do not.
- **Private values.** $`Q`$ is the set of values outside $`P_h`$ accepted at $`h`$ by some label in $`H`$. The *holders* of $`q \in Q`$ are the labels in $`H`$ that accept $`q`$ at $`h`$.
- **Common values.** For $`q \in Q`$ and $`b \neq h`$, $`\mathrm{Com}_b(q)`$ is the set of values in $`P_b`$ that every holder of $`q`$ accepts at $`b`$. Side $`b`$ is *tight* for $`q`$ if $`\mathrm{Com}_b(q)`$ is nonempty and $`S_b(z) = \mathrm{Com}_b(q)`$ for every holder $`z`$.

### Columns

Each column has a value $`t`$, which is output at $`h`$. It may also *fix* values at some sides other than $`h`$. At its other sides it is *free*.

- $`E_p`$, for $`p \in P_h`$: value $`p`$, nothing fixed.
- $`K_p`$, for $`p \in P_h`$: value $`p`$; it fixes $`b`$ to $`k`$ whenever $`\sigma_b(k) = p`$.
- Columns of $`q`$, for $`q \in Q`$: value $`q`$. Each fixes every tight side of $`q`$, and at most one side that is not tight. A value fixed at $`b`$ must lie in $`\mathrm{Com}_b(q)`$. All columns of this kind are included.
- $`X_g`$, for $`g \in N`$: value $`t_0`$, nothing fixed. Here $`t_0`$ is one value from $`P_h`$ or, if $`P_h`$ is empty, from $`Q`$. (If $`P_h`$ is empty, so are all $`P_b`$. Then $`Q`$ is nonempty by the choice of $`h`$, and no side is tight for any value.)

So in every case, **a column with a private value fixes all tight sides of that value.** (3)

> **Lean:** [`VCol`](Conjecture3Reduced.lean#L862).

### Rows

Each row has at most one *filler pair* $`(\beta, \kappa)`$ with $`\beta \neq h`$ and $`\kappa \in P_\beta`$. It also uses its own version $`f^r`$ of the labels $`f_b(k)`$, equal to $`f`$ unless stated.

- $`R_{x,t}`$, for $`x \in H`$ and $`t \in S_h(x)`$. If $`t`$ is public, and at some side $`\beta`$ that $`x`$ uses, $`x`$ rejects the value $`\kappa`$ fixed there by $`K_t`$, choose one such $`(\beta, \kappa)`$ as filler pair. Otherwise there is none.
- $`R_g`$, for $`g \in N`$: no filler pair.
- $`F_{y,b,k}`$, for each label $`y`$ forced at $`b`$ and each $`k`$ it accepts there: $`f^r_b(k) = y`$, and the filler pair is $`(b, k)`$ if $`b \neq h`$. If $`b = h`$ there is none.

> **Lean:** [`VRow`](Conjecture3Reduced.lean#L877).

### Cells

The label in row $`r`$ and column $`j`$, where $`j`$ has value $`t`$, is given by the first rule that applies:

1. If $`r = R_g`$ and $`j = X_g`$: the label $`g`$.
2. If $`r`$ has filler pair $`(\beta, \kappa)`$ and $`j`$ fixes $`\beta`$ to $`\kappa`$: the filler $`f^r_\beta(\kappa)`$.
3. If $`r = R_{x,t}`$ with this same $`t`$: the label $`x`$.
4. If $`t`$ is public: the label $`f^r_h(t)`$.
5. If $`t = q`$ is private: a *stand-in* $`z_r(q)`$, which is a holder of $`q`$ chosen once for each row and value. If $`r`$ has filler pair $`(\beta, \kappa)`$, choose a holder that rejects $`\kappa`$ at $`\beta`$ if there is one; otherwise a holder $`z`$ with $`S_\beta(z) \neq \mathrm{Com}_\beta(q)`$ if there is one; otherwise any holder.

### Plans

Under every plan, a forced label is at its only side. In the *default plan*, labels of $`H`$ are at $`h`$ and labels of $`N`$ at any side they use. In addition there is a plan $`(m, b_0, k_0)`$ for each flexible label $`m`$, side $`b_0 \neq h`$ and value $`k_0 \in S_{b_0}(m)`$: label $`m`$ is at $`b_0`$, all other labels of $`H`$ are at $`h`$, and every other label of $`N`$ is at a side it uses *other than* $`b_0`$, which exists because it uses at least two.

The output in column $`j`$ at side $`b`$ is as follows.

- At $`b = h`$: the value $`t`$ of the column. At a side fixed by $`j`$: the fixed value.
- At a free side $`b`$, if $`j = X_g`$ and $`g`$ is at $`b`$: a value in $`S_b(g)`$, namely $`k_0`$ if $`g = m`$.
- At a free side $`b = b_0`$, if $`m \in H`$: $`k_0`$, except when $`t`$ is private, $`k_0 \in \mathrm{Com}_b(t)`$ and $`S_b(m)`$ has a value outside $`\mathrm{Com}_b(t)`$. In that case, such a value. (4)
- Otherwise arbitrary.

The second and third items never compete, since if $`m \in H`$ then every $`g \in N`$ avoids $`b_0`$.

### Legality

Let $`x`$ be the label shown in column $`j`$, with value $`t`$, and let $`b`$ be its side.

- *Rule 1.* $`g`$ is at a side $`b \neq h`$, nothing is fixed, and the output is a value it accepts.
- *Rule 2.* The filler is forced at $`\beta`$, the output there is $`\kappa`$, and it accepts $`\kappa`$.
- *Rule 4.* The label is forced at $`h`$ and accepts the output $`t`$.
- *Rules 3 and 5.* The label $`x \in H`$ accepts $`t`$ at $`h`$. If it is at $`h`$, we are done. Otherwise $`x = m`$ and $`b = b_0`$. If $`b`$ is free, the output (4) lies in $`S_b(m)`$. If $`b`$ is fixed and $`t`$ is private, the fixed value lies in $`\mathrm{Com}_b(t)`$, so the holder $`m`$ accepts it. If $`b`$ is fixed and $`t`$ is public, then $`j = K_t`$ and we are in rule 3, in row $`R_{m,t}`$. If $`m`$ rejected the fixed value, the row would have a filler pair, and $`K_t`$ fixes that pair, so rule 2 would have applied instead.

### Decoding

Fix a plan and a row $`r`$, and suppose two columns give the same side $`b`$ and the same output.

*Side $`b = h`$.* The output is the column’s value $`t`$. Labels from rules 1 and 2 are not at $`h`$. The label given by rules 3 to 5 depends only on $`r`$ and $`t`$. So the labels agree.

*Side $`b \neq h`$.* A label of this row at $`b`$ is one of three: the label $`g`$, if $`r = R_g`$ (rule 1); the filler $`f^r_\beta(\kappa)`$, if $`b = \beta`$ (rule 2); or the moved label $`m \in H`$, if $`b = b_0`$ (rules 3 and 5). The first excludes the second, because $`R_g`$ has no filler pair. It excludes the third, because $`g`$ avoids $`b_0`$ when $`m \in H`$. So the only possible clash is between the filler, whose output is $`\kappa`$, and $`m`$, with $`b = \beta = b_0`$. We show that **$`m`$ never outputs $`\kappa`$ at $`\beta`$.**

Let $`m`$ be shown in column $`j`$, of value $`t`$, by rule 3 or 5. Since rule 2 did not apply, $`j`$ does not fix $`\beta`$ to $`\kappa`$. If $`j`$ fixes $`\beta`$ to another value, that value is the output. So let $`\beta`$ be free in $`j`$.

- If $`m`$ rejects $`\kappa`$ at $`\beta`$, legality shows that it does not output $`\kappa`$. This covers rule 3, because $`r = R_{m,t}`$ has a filler pair only if $`m`$ rejects it.
- Otherwise $`m = z_r(q)`$ is a stand-in, $`t = q`$, and $`m`$ accepts $`\kappa`$. By the choice of stand-ins, every holder of $`q`$ accepts $`\kappa`$ at $`\beta`$, so $`\kappa \in \mathrm{Com}_\beta(q)`$. Since $`\beta`$ is free in $`j`$, (3) says that $`\beta`$ is not tight for $`q`$. As $`\mathrm{Com}_\beta(q)`$ is nonempty, some holder $`z`$ has $`S_\beta(z) \neq \mathrm{Com}_\beta(q)`$, and by the choice of stand-ins $`m`$ is such a holder. Holders accept all common values, so $`S_\beta(m)`$ has a value outside $`\mathrm{Com}_\beta(q)`$. By (4), $`m`$ then outputs a value outside $`\mathrm{Com}_\beta(q)`$: either $`k_0`$ itself or the exceptional value. So it does not output $`\kappa`$.

### Coverage

Let $`(x, b, k) \in T`$.

- *$`x`$ forced, $`b = h`$.* Row $`F_{x,h,k}`$ and column $`E_k`$: rule 4 shows $`x`$, with output $`k`$.
- *$`x`$ forced, $`b \neq h`$.* Row $`F_{x,b,k}`$ and column $`K_p`$ with $`p = \sigma_b(k)`$, which fixes $`b`$ to $`k`$: rule 2 shows $`x`$, with output $`k`$.
- *$`x \in N`$.* Then $`b \neq h`$. Row $`R_x`$, column $`X_x`$, plan $`(x, b, k)`$: rule 1 shows $`x`$, with output $`k`$.
- *$`x \in H`$, $`b = h`$.* Row $`R_{x,k}`$ and the default plan, with column $`E_k`$ if $`k`$ is public and any column of $`k`$ if it is private. Rule 2 does not apply, because $`E_k`$ fixes nothing and the row has no filler pair when $`k`$ is private. So rule 3 shows $`x`$, with output $`k`$.
- *$`x \in H`$, $`b \neq h`$, and $`x`$ accepts a public value $`p`$ at $`h`$.* Row $`R_{x,p}`$, column $`E_p`$, plan $`(x, b, k)`$: rule 3 shows $`x`$, and by (4) the output is $`k`$.
- *$`x \in H`$, $`b \neq h`$, and all values of $`x`$ at $`h`$ are private.* Let $`q`$ be one of them. Row $`R_{x,q}`$ has no filler pair, so rule 3 shows $`x`$ in every column of $`q`$. Use plan $`(x, b, k)`$. If $`k \in \mathrm{Com}_b(q)`$, some column of $`q`$ fixes $`b`$ to $`k`$. If not, then $`S_b(x) \neq \mathrm{Com}_b(q)`$, so $`b`$ is not tight. A column of $`q`$ that fixes only the tight sides is free at $`b`$, and by (4) the output there is $`k`$.

All three conditions of Lemma 3 hold, so every nonempty finite $`S`$ is a support of panel (g). Conversely, every support is nonempty, and the saturated structure realizes every distribution, hence every nonempty support. This proves Theorem 1(a). ∎

**Why it works.** The danger is that $`D`$ confuses the moved label with a filler. Each row therefore carries at most one filler pair away from home, which is enough because the public values of any other side inject into those of the home side. The choice of stand-in then keeps the moved label away from that one pair.

> **Lean:** [`home_side`](Conjecture3Reduced.lean#L829), [`every_support`](Conjecture3Reduced.lean#L895), [`panelG_every_support`](Conjecture3Reduced.lean#L1463), [`same_supports`](Conjecture3Reduced.lean#L1594).

## 5. The machine-checked version

`Conjecture3Reduced.lean` proves these statements in Lean 4.33.1 with its standard library only. It uses no `sorry`, and the only axioms are Lean’s standard `propext`, `Classical.choice` and `Quot.sound`. Probabilities take values in an arbitrary ordered field, and the file instantiates the rational numbers. The real numbers are another such field; they are not instantiated because Lean’s standard library does not include them.

| In this note | In the Lean file |
| --- | --- |
| Panel (g); saturated structure | `PanelG`, `panelG`; `saturated` |
| Section 2, Step 2 | `no_box`, `share` |
| Section 2, Step 4 | `no_plan` |
| Theorem 1(b) | `star_in_saturated`, `star_excluded` |
| Lemma 3 | `table_test`, `every_finite_support` |
| Home side and injections | `home_side` |
| Columns; rows | `VCol`; `VRow` |
| Section 4 | `every_support` |
| Theorem 1(a) | `panelG_every_support`, `same_supports` |
| Corollary 2 | `conjecture3_false`, `equality_reading_false`, `single_size_false` |

The Lean proof follows the same construction with small differences in bookkeeping. For example, it uses maps from the home side’s public values onto those of the other sides instead of the injections $`\sigma_b`$, and it lets $`D`$ pick its value without the random function $`\tau`$.

## 6. Earlier work

This is not the first refutation. Blaschke’s preprint [2], dated 3 December 2026, states both halves of Theorem 1 for the same two structures. Its Theorem 10 is Theorem 1(a), and its Theorem 2 is Theorem 1(b) for the same distribution with labels exchanged. Its proof of the support theorem uses the same main idea as Section 4: choose the side with the most public values and inject the public values of the other sides into it. It also covers further structures and refutes Conjecture 1 of [1]. We found [2] on 25 December 2026, after the proof here and its Lean version were finished. We have not checked the proofs in [2].

## References

[1] M. Maciel Ansanelli, E. Wolfe and R. W. Spekkens, “The Observational Partial Order of Causal Structures with Latent Variables”, *Journal of Causal Inference* 14(1), 2026. arXiv:2502.07891v3. Conjecture and figure numbers are those of arXiv version 3.

[2] C. Blaschke, “Higher-arity latent common causes: classifying four-node causal graphs, refuting binary and support conjectures, and separating arbitrary-arity confounders”, preprint, version 1.0.0, 3 December 2026. doi:10.5281/zenodo.24771020.
