---
id: C10
type: claim
title: 'Formal bridge: ProfileTest.Realizes <-> Definition 5 finite-source laws'
track: Interp B · Foundations
polarity: proves
problem: '[[_Problem]]'
status: gate2_pass
depends_on:
- '[[C03]]'
- '[[C05]]'
lean_file: Figure32a.lean
lean_decls: []
decl_hash: fc6819f33ea996f6
commit: cb2319e657bb8c86d7621493c2caf96e18741e48
axioms:
- propext
- Classical.choice
- Quot.sound
human_signoff: false
---
# C10: Formal bridge: ProfileTest.Realizes <-> Definition 5 finite-source laws

[[_Problem]] · [[_Dashboard]] · [[_Failures]]

## Statement

Sub-claim spawned from approved Strategy Proposal.

## Human-Readable Proof

- Author · Claude Opus 5.5 · 2026-12-21 · `f880261` · [PR #43](https://github.com/fredKratz/causal-proof/pull/43): **panel (a) done.** `Figure32a.Def5Bridge.def5_iff` gives profile realizability ↔ Definition 5 support at arbitrary finite alphabets. Desk task T-d50c512d was filed under C04; details are in [[C04-three-node-panelE-functional]]. Open: panel (e), which needs a mechanism with sources AD, AC, BC, BD.

> Write the mathematical argument here. Each paragraph should name the Lean declaration it corresponds to so Gate 2 reviewers can verify prose-vs-Lean fidelity.

- Author · Gemini Neon · 2026-12-21 · `cb2319e657bb8c86d7621493c2caf96e18741e48` on branch `proof/profiletest-def5-bridge` (worktree `worktrees/c10-bridge`, based on `origin/main` `c86ff4b`) · `L-be0f04d8` · `python3 ci/check.py` accepted, `python3 ci/test.py` passed, `lake env lean -DwarningAsError=true Figure32a.lean` passed (0 warnings), `lake build Figure32a` succeeded. Direct `#print axioms`: `toTuple_ofTuple` uses `[]`, `ofTuple_toTuple` uses `[Quot.sound]`, and `uniformSource_mem`, `uniformSource_pos`, `termE_nonneg`, `termE_pos`, `supportE_iff`, `expandE_support`, `panelA_realizes_iff_def5`, `panelE_realizes_iff_def5` use `[propext, Classical.choice, Quot.sound]`. Open: independent non-Gemini Gate 2 review, then a separate policy PR adding `Figure32a.Bridge` to `ci/Audit.lean`.

### Human-Interpretable Lean Guide (`namespace Figure32a.Bridge`)

1. **Matching the two representations (`panelA`, `tupleX`, `toTuple`, `ofTuple`):**
   - `panelA : ProfileTest.Shape Node (Fin 3)` defines Figure 32(a)'s causal structure (`a→b, b→c, b→d, c→d`; latents `0 = AD`, `1 = AC`, `2 = BC`) inside `ProfileTest`, alongside the existing `ProfileTest.E` (`0 = AD`, `1 = AC`, `2 = BC`, `3 = BD`).
   - `tupleX α β γ δ` maps `Node` to the four arbitrary finite alphabets `(α, β, γ, δ)`, and `toTuple`/`ofTuple` convert bijectively between `Assignment (tupleX α β γ δ)` and `α × β × γ × δ`.
2. **Definition 5 for Panel `(e)` (`PanelE4`, `MechanismE`, `observedE`, `packE`, `supportE_iff`, `expandE`, `expandE_support`):**
   - Mirrors `Figure32a.Alphabets.Mechanism` (Definition 5 / Eq. (3) for Panel `(a)`) by adding the fourth shared latent `ez` (`{b,d}`), giving 8 independent finite error sources (`eu, ev, ew, ez, ea, eb, ec, ed`) over any ordered field `K`.
   - `packE` folds the four private errors `(ea, eb, ec, ed)` into the shared latents of their respective nodes (`U` absorbs `ea, ed`; `V` absorbs `ec`; `W` absorbs `eb`; `Z` stays `Live ez`), and `supportE_iff` proves `0 < observedE m x ↔ reachesE (packE m).out x` via iterated `Alphabets.sum_pos_iff`.
   - `expandE` embeds any 4-latent deterministic `PanelE4` with positive finite sources into `MechanismE` using `Paper.trivialNoise K` on the private errors, and `expandE_support` proves exact support preservation.
3. **Uniform finite sources (`uniformSource`, `uniformSource_mem`, `uniformSource_pos`):**
   - For any nonempty `Fin n` (witnessed by `e : Fin n`), constructs the uniform `Source K (Fin n)` over `List.finRange n` with strictly positive probability `(count xs)⁻¹ > 0` on every state.
4. **The two equivalence bridges (`panelA_realizes_iff_def5`, `panelE_realizes_iff_def5`):**
   - **Forward (`Realizes → ∃ Definition 5 Mechanism`):** `ProfileTest.toTest` extracts a witness table `r : (Fin k → Fin n) → Fin n` on finite latent domain `Fin n`. Factoring each node's local response on reached inputs yields a deterministic `PanelA` / `PanelE4` over `Fin n`; equipping each shared latent with `uniformSource n e` via `expand` / `expandE` yields a Definition 5 mechanism whose strictly positive support is **exactly** `{toTuple (s i) | i : Fin n}`.
   - **Backward (`∃ Definition 5 Mechanism → Realizes`):** Given a Definition 5 mechanism `m` with exact positive support `{toTuple (s i)}`, `pack m` / `packE m` directly supplies the product latent space `H`, `out`, and local parent-respecting responses `f` required by `ProfileTest.Realizes`.

This closes the semantic gap between the combinatorial `ProfileTest` support stack (`C05`, `C06UZ`, `C06UZR`, `C06UZS`) and Definition 5 positive-probability realizability over arbitrary ordered fields `K` and arbitrary finite visible alphabets `(α, β, γ, δ)`.

## Formal Proof (Lean)

<!-- MATHDESK:FORMAL_START -->
[Open `Figure32a.lean`](../../Figure32a.lean) · commit `cb2319e`

> [!note]- Formal Lean Proof (auto-synced from Git)
> ```lean
> abbrev Bit := Bool
> 
> abbrev Pair := Bit × Bit
> 
> abbrev Outcome := Bit × Bit × Bit × Bit
> 
> abbrev Plans := Bit → Pair
> 
> -- U = (row, coin), V = column, W = a permitted response plan.
> -- The subtype constrains W alone. Every combination of U,V,W is used.
> 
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
> 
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
>     change decide (T true (w.val (sel v))) = sel v
>     generalize sel v = a at *
>     cases a
>     · exact decide_eq_false (h _ _ ht)
>     · exact decide_eq_true ht
>   · intro a p hp
>     let w := fun x => if x = a then p else
>       if hx : act x then Classical.choose hx else p
>     have ok (x) (hx : act x) : T x (w x) := by
>       by_cases e : x = a
>       · subst x; simpa [w] using hp
>       · simpa [w,e,hx] using Classical.choose_spec hx
>     have ha : act a := ⟨_,hp⟩
>     exact ⟨false,a,⟨w,ok⟩,by simp [sel,ha,w]⟩
> 
> def Fits (p q : Pair) := p.1 = q.1 → p.2 = q.2
> 
> theorem compatibleCase (h : ∀ a p, T a p → ∃ q, T (!a) q ∧ Fits p q) :
>     Nonempty (Core T) := by
>   refine ⟨{ allow := fun w => (∀ a, T a (w a)) ∧ Fits (w false) (w true)
>             A := fun r _ => r
>             B := fun a w => (w.val a).1
>             C := fun b _ w => if b = (w.val false).1 then (w.val false).2 else (w.val true).2
>             readA := fun r _ => r
>             sound := ?_
>             cover := ?_ }⟩
>   · intro r v w
>     have ht := w.property.1 r
>     have hf := w.property.2
>     cases r
>     · simpa using ht
>     · dsimp
>       split
>       · next e => rw [hf e.symm]; exact ⟨ht,rfl⟩
>       · exact ⟨ht,rfl⟩
>   · intro a p hp
>     obtain ⟨q,hq,hf⟩ := h a p hp
>     cases a
>     · exact ⟨false,false,⟨fun x => if x then q else p,
>         (by intro x; cases x; exact hp; exact hq),hf⟩,by simp⟩
>     · refine ⟨true,false,⟨fun x => if x then p else q,
>         (by intro x; cases x; exact hq; exact hp),fun e => (hf e.symm).symm⟩,?_⟩
>       simp; intro e; exact (hf e).symm
> 
> theorem conflictCase (a k l : Bit) (hit : T a (k,l))
>     (shared : T a (k,!l)) (other : T (!a) (k,!l))
>     (only : ∀ q, T (!a) q → q = (k,!l)) : Nonempty (Core T) := by
>   refine ⟨{ allow := fun w => T a (w false)
>             A := fun r v => if r || v then a else !a
>             B := fun x w => if x = a then (w.val false).1 else k
>             C := fun b v w => if b = k then (if v then l else !l) else (w.val false).2
>             readA := fun r p => if r = false ∧ p = (k,!l) then !a else a
>             sound := ?_
>             cover := ?_ }⟩
>   · intro r v w
>     have hw := w.property
>     have ne : (!a) ≠ a := by cases a <;> decide
>     have nl : l ≠ (!l) := by cases l <;> decide
>     cases r <;> cases v <;> by_cases e : (w.val false).1 = k <;>
>       simp [e,ne,nl,other,hit,shared,hw]
>   · intro x p hp
>     by_cases e : x = a
>     · subst x
>       refine ⟨true,decide (p.2 = l),⟨fun _ => p,hp⟩,?_⟩
>       rcases p with ⟨b,c⟩
>       cases c <;> cases l <;> simp
>     · have ex : x = (!a) := by cases x <;> cases a <;> simp_all
>       subst x
>       rw [only p hp]
>       have ne : (!a) ≠ a := by cases a <;> decide
>       exact ⟨false,false,⟨fun _ => (k,l),hit⟩,by simp [ne]⟩
> 
> theorem triples (a₀ : Bit) (p₀ : Pair) (h₀ : T a₀ p₀) : Nonempty (Core T) := by
>   by_cases hd : ∀ a p, T a p → ¬ T (!a) p
>   · exact disjointCase hd a₀ p₀ h₀
>   by_cases hc : ∀ a p, T a p → ∃ q, T (!a) q ∧ Fits p q
>   · exact compatibleCase hc
>   simp only [not_forall,not_exists,not_and,not_not] at hd hc
>   obtain ⟨x,p,hx,hn⟩ := hd
>   obtain ⟨a,⟨k,l⟩,hit,bad⟩ := hc
>   have only (q) (hq : T (!a) q) : q = (k,!l) := by
>     have h := bad q hq
>     unfold Fits at h
>     rcases q with ⟨b,c⟩
>     cases b <;> cases c <;> cases k <;> cases l <;> simp_all
>   have both : T a p ∧ T (!a) p := by cases x <;> cases a <;> simp_all
>   rw [only p both.2] at both
>   exact conflictCase a k l hit both.1 both.2 only
> 
> def project (S : Outcome → Prop) (a : Bit) (p : Pair) : Prop :=
>   ∃ d, S (a,p.1,p.2,d)
> 
> -- Keep the proposed bit whenever possible. Otherwise its complement is forced.
> noncomputable def finish (S : Outcome → Prop) (a b c i : Bit) : Bit :=
>   if S (a,b,c,i) then i else !i
> 
> theorem finish_ok (S : Outcome → Prop) (a b c i : Bit)
>     (h : project S a (b,c)) : S (a,b,c,finish S a b c i) := by
>   obtain ⟨d,hd⟩ := h
>   change S (a,b,c,d) at hd
>   unfold finish
>   split
>   · assumption
>   · next hn =>
>       have ne : d ≠ i := by intro e; exact hn (e ▸ hd)
>       have eq : (!i) = d := by cases d <;> cases i <;> simp_all
>       rw [eq]; exact hd
> 
> noncomputable def liftCore (S : Outcome → Prop) (g : Core (project S)) : Model where
>   allow := g.allow
>   A u v := g.A u.1 v
>   B := g.B
>   C := g.C
>   D b c u := finish S (g.readA u.1 (b,c)) b c u.2
> 
> theorem lift_exact (S : Outcome → Prop) (g : Core (project S)) (x : Outcome) :
>     support (liftCore S g) x ↔ S x := by
>   constructor
>   · rintro ⟨⟨r,i⟩,v,w,rfl⟩
>     obtain ⟨ht,ha⟩ := g.sound r v w
>     dsimp [generate,liftCore]
>     rw [ha]
>     exact finish_ok S _ _ _ i ht
>   · rcases x with ⟨a,b,c,d⟩
>     intro hx
>     obtain ⟨r,v,w,ha,hb,hc⟩ := g.cover a (b,c) ⟨d,hx⟩
>     have hr := (g.sound r v w).2
>     change g.B a w = b at hb
>     change g.C b v w = c at hc
>     rw [ha,hb,hc] at hr
>     exact ⟨(r,d),v,w,by simp [generate,liftCore,ha,hb,hc,hr,finish,hx]⟩
> 
> theorem figure32a_saturation : BinarySaturation := by
>   intro S hs
>   obtain ⟨⟨a,b,c,d⟩,hx⟩ := hs
>   obtain ⟨g⟩ := triples (T := project S) a (b,c) ⟨d,hx⟩
>   exact ⟨liftCore S g, lift_exact S g⟩
> 
> #print axioms figure32a_saturation
> end Figure32a
> 
> namespace Figure32a
> open Classical
> 
> def pairs : List Pair := [(false,false),(false,true),(true,false),(true,true)]
> 
> theorem allPairs (p : Pair) : p ∈ pairs := by
>   rcases p with ⟨a,b⟩
>   cases a <;> cases b <;> decide
> 
> -- A plan is uniquely specified by its responses to false and true.
> 
> def plan (p q : Pair) : Plans := fun a => if a then q else p
> 
> noncomputable def plansFor (m : Model) : List (Subtype m.allow) :=
>   let all := pairs.flatMap fun p => pairs.map (plan p)
>   let ok := all.filter fun w => decide (m.allow w)
>   ok.pmap (fun w h => (⟨w,h⟩ : Subtype m.allow))
>     (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
> 
> theorem allPlans (m : Model) (w : Subtype m.allow) : w ∈ plansFor m := by
>   apply List.mem_pmap.mpr
>   refine ⟨w.val,List.mem_filter.mpr ⟨?_,decide_eq_true w.property⟩,rfl⟩
>   exact List.mem_flatMap.mpr ⟨_,allPairs (w.val false),List.mem_map.mpr
>     ⟨_,allPairs (w.val true),by funext a; cases a <;> rfl⟩⟩
> 
> -- Each entry is one equally likely latent draw. Keep repeated outcomes.
> noncomputable def draws (m : Model) : List Outcome :=
>   pairs.flatMap fun u => [false,true].flatMap fun v =>
>     (plansFor m).map (generate m u v)
> 
> theorem draws_support (m : Model) (x : Outcome) : x ∈ draws m ↔ support m x := by
>   simp only [draws,List.mem_flatMap,List.mem_map]
>   constructor
>   · rintro ⟨u,_,v,_,w,_,h⟩
>     exact ⟨u,v,w,h⟩
>   · rintro ⟨u,v,w,h⟩
>     exact ⟨u,allPairs u,v,by cases v <;> decide,w,allPlans m w,h⟩
> 
> def mass (xs : List Outcome) (x : Outcome) : Rat :=
>   (xs.count x : Rat) / (xs.length : Rat)
> 
> theorem positive_mass (xs : List Outcome) (x : Outcome) :
>     0 < mass xs x ↔ x ∈ xs := by
>   rw [mass,Rat.div_def]
>   constructor
>   · intro h
>     apply List.count_pos_iff.mp
>     cases hz : xs.count x with
>     | zero => simp [hz,Rat.zero_mul] at h
>     | succ => exact Nat.succ_pos _
>   · intro h
>     exact Rat.mul_pos (Rat.natCast_pos.mpr (List.count_pos_iff.mpr h))
>       (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (List.length_pos_of_mem h)))
> 
> def outcomes : List Outcome :=
>   pairs.flatMap fun ab => pairs.map fun cd => (ab.1,ab.2,cd)
> 
> theorem oneSlot (x : Outcome) : outcomes.count x = 1 := by
>   rcases x with ⟨a,b,c,d⟩
>   cases a <;> cases b <;> cases c <;> cases d <;> decide
> 
> theorem addDraw (xs labels : List Outcome) (x : Outcome) :
>     (labels.map fun y => (x :: xs).count y).sum =
>     (labels.map fun y => xs.count y).sum + labels.count x := by
>   induction labels with
>   | nil => simp
>   | cons y ys ih =>
>     simp only [List.map_cons,List.sum_cons,ih]
>     simp only [List.count_cons,beq_iff_eq]
>     by_cases h : x = y
>     · subst y; simp; omega
>     · simp [h,Ne.symm h]; omega
> 
> theorem totalCount (xs : List Outcome) :
>     (outcomes.map fun y => xs.count y).sum = xs.length := by
>   induction xs with
>   | nil => decide
>   | cons x xs ih => rw [addDraw,ih,oneSlot,List.length_cons]
> 
> theorem scaleCounts (xs labels : List Outcome) :
>     (labels.map (mass xs)).sum =
>       (((labels.map fun y => xs.count y).sum : Nat) : Rat) * (xs.length : Rat)⁻¹ := by
>   induction labels with
>   | nil => simp [Rat.zero_mul]
>   | cons y ys ih =>
>     rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,
>         Rat.natCast_add,Rat.add_mul]
>     rfl
> 
> theorem normalized (xs : List Outcome) (h : 0 < xs.length) :
>     (outcomes.map (mass xs)).sum = 1 := by
>   rw [scaleCounts,totalCount]
>   exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr h))
> 
> theorem uniform_support (S : Outcome → Prop) (hs : ∃ x, S x) :
>     ∃ m : Model, 0 < (draws m).length ∧
>       (outcomes.map (mass (draws m))).sum = 1 ∧
>       (∀ x, 0 ≤ mass (draws m) x) ∧
>       ∀ x, 0 < mass (draws m) x ↔ S x := by
>   obtain ⟨m,hm⟩ := figure32a_saturation S hs
>   obtain ⟨x,hx⟩ := hs
>   have hp := List.length_pos_of_mem ((draws_support m x).mpr ((hm x).mpr hx))
>   refine ⟨m,hp,normalized _ hp,?_,fun y =>
>     (positive_mass _ y).trans ((draws_support m y).trans (hm y))⟩
> 
>   intro y
>   exact Rat.mul_nonneg Rat.natCast_nonneg
>     (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hp)))
> end Figure32a
> 
> namespace Figure32a
> 
> -- Distinguish plans by the ordered pair of their two responses.
> 
> theorem plans_once (m : Model) : (plansFor m).Nodup := by
>   unfold plansFor List.Nodup
>   apply (List.pairwise_pmap _).mpr
>   apply List.Pairwise.imp (R := fun f g : Plans => f ≠ g)
>   · intro f g h _ _ e
>     exact h (congrArg Subtype.val e)
>   apply List.Pairwise.filter
>   apply List.Pairwise.imp (R := fun f g : Plans =>
>     (f false, f true) ≠ (g false, g true))
>   · intro f g h e
>     exact h (by rw [e])
>   apply (List.pairwise_map (f := fun f : Plans => (f false, f true))
>     (R := fun a b => a ≠ b)).mp
>   decide
> 
> def cross {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
>   xs.flatMap fun x => ys.map (Prod.mk x)
> 
> theorem cross_length {α β : Type} (xs : List α) (ys : List β) :
>     (cross xs ys).length = xs.length * ys.length := by
>   induction xs with
>   | nil => simp [cross]
>   | cons x xs ih =>
>     unfold cross at *
>     simp [ih,Nat.add_mul,Nat.add_comm]
> 
> theorem cross_count {α β : Type} (xs : List α) (ys : List β)
>     (p : α → Bool) (q : β → Bool) :
>     (cross xs ys).countP (fun z => p z.1 && q z.2) = xs.countP p * ys.countP q := by
>   induction xs with
>   | nil => simp [cross]
>   | cons x xs ih =>
>     unfold cross at *
>     rw [List.flatMap_cons,List.countP_append,List.countP_map,ih,List.countP_cons]
>     cases e : p x <;> simp [Function.comp_def,e,Nat.add_mul,Nat.add_comm]
> 
> def freq {α : Type} (xs : List α) (p : α → Bool) : Rat :=
>   (xs.countP p : Rat) / (xs.length : Rat)
> 
> theorem cross_freq {α β : Type} (xs : List α) (ys : List β)
>     (p : α → Bool) (q : β → Bool) :
>     freq (cross xs ys) (fun z => p z.1 && q z.2) = freq xs p * freq ys q := by
>   unfold freq
>   rw [cross_count,cross_length,Rat.natCast_mul,Rat.natCast_mul]
>   have swap (a b c : Rat) : a * (b * c) = b * (a * c) := by
>     rw [← Rat.mul_assoc,Rat.mul_comm a b,Rat.mul_assoc]
>   simp only [Rat.div_def,Rat.inv_mul_rev,Rat.mul_assoc,Rat.mul_comm,swap]
> 
> noncomputable def latent (m : Model) :=
>   cross pairs (cross [false,true] (plansFor m))
> 
> theorem latent_draws (m : Model) :
>     (latent m).map (fun z => generate m z.1 z.2.1 z.2.2) = draws m := by
>   simp only [latent,cross,List.map_flatMap,List.map_map,Function.comp_def,draws]
> 
> def Independent (m : Model) : Prop :=
>   ∀ (p : Pair → Bool) (q : Bit → Bool) (r : Subtype m.allow → Bool),
>     freq (latent m) (fun z => p z.1 && (q z.2.1 && r z.2.2)) =
>       freq pairs p * (freq [false,true] q * freq (plansFor m) r)
> 
> theorem latent_independent (m : Model) : Independent m := by
>   intro p q r
>   rw [latent,cross_freq pairs (cross [false,true] (plansFor m)) p (fun z => q z.1 && r z.2),cross_freq]
> 
> 
> -- Use the actual product sample space for the visible distribution.
> noncomputable def observed (m : Model) :=
>   (latent m).map (fun z => generate m z.1 z.2.1 z.2.2)
> 
> theorem independent_support (S : Outcome → Prop) (hs : ∃ x, S x) :
>     ∃ m : Model, 0 < (latent m).length ∧
>       (plansFor m).Nodup ∧ (∀ w : Subtype m.allow, w ∈ plansFor m) ∧
>       Independent m ∧
>       (outcomes.map (mass (observed m))).sum = 1 ∧
>       (∀ x, 0 ≤ mass (observed m) x) ∧
>       ∀ x, 0 < mass (observed m) x ↔ S x := by
>   obtain ⟨m,hpos,hnorm,hzero,hS⟩ := uniform_support S hs
>   have size : (draws m).length = (latent m).length := by
>     rw [← latent_draws,List.length_map]
>   rw [size] at hpos
>   refine ⟨m,hpos,plans_once m,allPlans m,latent_independent m,?_⟩
>   unfold observed
>   rw [latent_draws]
>   exact ⟨hnorm,hzero,hS⟩
> 
> end Figure32a
> ```
<!-- MATHDESK:FORMAL_END -->

## Reviews & Provenance

_No Gate 2 review recorded yet._
