import Std

/-!
Conjecture 3 is false

Reduced, self-contained proof for Conjecture 3 of Maciel Ansanelli, Wolfe and Spekkens,
"The Observational Partial Order of Causal Structures with Latent Variables",
arXiv:2502.07891v3.

* `saturated`: one hidden cause of all four visible nodes.
* `panelG`: Figure 7.2(g). Arrows `A → B`, `B → C`, `B → D`,
  `C → D`; hidden causes of `{A, D}`, `{A, C}` and `{B, C, D}`; a private error at every node.

Main results, over any ordered field `K`:

* `same_supports`: the two structures have the same supports at every tuple of finite alphabets.
* `star_in_saturated`, `star_excluded`: the law `star`, at alphabet sizes (3, 2, 3, 3), is
  realized by `saturated` and not by `panelG`.
* `conjecture3_false`: so Conjecture 3, as printed, fails for this pair.
* `equality_reading_false`: so does the version with equality in place of inclusion.
* `single_size_false`: both versions already fail at the single size (3, 2, 3, 3).

This is not the first refutation. The same result, for the same two structures, is stated in
C. Blaschke, "Higher-arity latent common causes", preprint, version 1.0.0, 3 December 2026,
doi:10.5281/zenodo.24771020 (its Theorems 2 and 10). This file is a separate, machine-checked
proof. `PROOF.md` gives the argument in words.

`Conjecture3.lean` has a second, simpler counterexample to the printed version.
-/

namespace Conjecture3Reduced
open Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-! === 1. Finite probability sources === -/

section Sources
variable {X Y : Type}

def cross (xs : List X) (ys : List Y) : List (X × Y) :=
  xs.flatMap fun x => ys.map (Prod.mk x)

theorem mem_cross {xs : List X} {ys : List Y} {x : X} {y : Y}
    (hx : x ∈ xs) (hy : y ∈ ys) : (x, y) ∈ cross xs ys := by
  simp only [cross, List.mem_flatMap, List.mem_map]
  exact ⟨x, hx, y, hy, rfl⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
def weighted (p : X → K) : List X → (X → K) → K
  | [], _ => 0
  | x :: xs, f => p x * f x + weighted p xs f

/-- A finite normalized discrete distribution over `K`. -/
structure Source (K X : Type) [Field K] [LE K] where
  states : List X
  prob : X → K
  nn : ∀ x, 0 ≤ prob x
  total : weighted prob states (fun _ => 1) = 1

def Source.sum (s : Source K X) (f : X → K) : K :=
  weighted s.prob s.states f

/-- Only states listed with strictly positive weight contribute to sums. -/
def Live (s : Source K X) (x : X) : Prop :=
  x ∈ s.states ∧ 0 < s.prob x

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_append (p : X → K) (xs ys : List X) (f : X → K) :
    weighted p (xs ++ ys) f = weighted p xs f + weighted p ys f := by
  induction xs with
  | nil => simp only [List.nil_append, weighted]; grind
  | cons x xs ih => simp only [List.cons_append, weighted, ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_const_mul (p : X → K) (xs : List X) (k : K) (f : X → K) :
    weighted p xs (fun x => k * f x) = k * weighted p xs f := by
  induction xs with
  | nil => simp only [weighted]; grind
  | cons x xs ih => simp only [weighted, ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_map (p : X → K) (q : Y → K) (x : X) (ys : List Y) (f : X × Y → K) :
    weighted (fun z : X × Y => p z.1 * q z.2) (ys.map (Prod.mk x)) f =
      p x * weighted q ys (fun y => f (x, y)) := by
  induction ys with
  | nil => simp only [List.map_nil, weighted]; grind
  | cons y ys ih => simp only [List.map_cons, weighted, ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_cross (p : X → K) (q : Y → K) (xs : List X) (ys : List Y) (f : X × Y → K) :
    weighted (fun z : X × Y => p z.1 * q z.2) (cross xs ys) f =
      weighted p xs (fun x => weighted q ys (fun y => f (x, y))) := by
  induction xs with
  | nil => simp only [cross, List.flatMap_nil, weighted]
  | cons x xs ih =>
    simp only [cross, List.flatMap_cons, weighted_append, weighted_map, weighted]
    exact congrArg (p x * weighted q ys (fun y => f (x, y)) + ·) ih

theorem weighted_le (p : X → K) (nn : ∀ x, 0 ≤ p x) (xs : List X) (f g : X → K)
    (h : ∀ x ∈ xs, 0 < p x → f x ≤ g x) : weighted p xs f ≤ weighted p xs g := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hd : p x * f x ≤ p x * g x := by
      by_cases e : 0 < p x
      · exact OrderedRing.mul_le_mul_of_nonneg_left (h x List.mem_cons_self e) (nn x)
      · have z : p x = 0 := by have := nn x; grind
        rw [z]; grind
    simp only [weighted]; grind

theorem sum_le (s : Source K X) (f g : X → K) (h : ∀ x, Live s x → f x ≤ g x) :
    s.sum f ≤ s.sum g :=
  weighted_le _ s.nn _ f g (fun x hx hp => h x ⟨hx, hp⟩)

theorem sum_congr (s : Source K X) (f g : X → K) (h : ∀ x, Live s x → f x = g x) :
    s.sum f = s.sum g := by
  have a := sum_le s f g (fun x hx => by rw [h x hx]; grind)
  have b := sum_le s g f (fun x hx => by rw [h x hx]; grind)
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_mul (s : Source K X) (k : K) (f : X → K) :
    s.sum (fun x => k * f x) = k * s.sum f :=
  weighted_const_mul _ _ _ _

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_mul_right (s : Source K X) (k : K) (f : X → K) :
    s.sum (fun x => f x * k) = s.sum f * k := by
  have e := sum_mul s k f
  have : (fun x => f x * k) = fun x => k * f x := by funext x; grind
  rw [this, e]; grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_add (s : Source K X) (f g : X → K) :
    s.sum (fun x => f x + g x) = s.sum f + s.sum g := by
  unfold Source.sum
  induction s.states with
  | nil => simp only [weighted]; grind
  | cons x xs ih => simp only [weighted, ih]; grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_one (s : Source K X) : s.sum (fun _ => 1) = 1 := s.total

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_const (s : Source K X) (k : K) : s.sum (fun _ => k) = k := by
  have e := sum_mul s k (fun _ => 1)
  rw [sum_one] at e
  have : (fun _ : X => k) = fun _ => k * 1 := by funext x; grind
  rw [this, e]; grind

theorem sum_nonneg (s : Source K X) (f : X → K) (h : ∀ x, 0 ≤ f x) : 0 ≤ s.sum f := by
  have := sum_le s (fun _ => 0) f (fun x _ => h x)
  rw [sum_const] at this
  exact this

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_zero (p : X → K) (xs : List X) :
    weighted p xs (fun _ => (0 : K)) = 0 := by
  induction xs with
  | nil => simp [weighted]
  | cons _ xs ih => simp only [weighted, ih]; grind

theorem weighted_pos_iff (p : X → K) (nn : ∀ x, 0 ≤ p x) (xs : List X) (f : X → K)
    (hf : ∀ x, 0 ≤ f x) :
    0 < weighted p xs f ↔ ∃ x ∈ xs, 0 < p x ∧ 0 < f x := by
  induction xs with
  | nil => simp only [weighted, List.not_mem_nil, false_and, exists_false, iff_false]; grind
  | cons x xs ih =>
    have tnn : 0 ≤ weighted p xs f := by
      have := weighted_le p nn xs (fun _ => 0) f (fun y _ _ => hf y)
      rw [weighted_zero] at this; exact this
    have hnn : 0 ≤ p x * f x := OrderedRing.mul_nonneg (nn x) (hf x)
    simp only [weighted, List.mem_cons]
    constructor
    · intro h
      by_cases e : 0 < p x * f x
      · refine ⟨x, .inl rfl, ?_, ?_⟩
        · by_cases hp : 0 < p x
          · exact hp
          · have : p x = 0 := by have := nn x; grind
            rw [this] at e; grind
        · by_cases hfx : 0 < f x
          · exact hfx
          · have : f x = 0 := by have := hf x; grind
            rw [this] at e; grind
      · have hrest : 0 < weighted p xs f := by grind
        obtain ⟨y, hy, hp, hfy⟩ := ih.mp hrest
        exact ⟨y, .inr hy, hp, hfy⟩
    · rintro ⟨y, rfl | hy, hp, hfy⟩
      · have : 0 < p y * f y := OrderedRing.mul_pos hp hfy
        grind
      · have : 0 < weighted p xs f := ih.mpr ⟨y, hy, hp, hfy⟩
        grind

theorem sum_live_iff (s : Source K X) (f : X → K) (h : ∀ x, 0 ≤ f x) :
    0 < s.sum f ↔ ∃ x, Live s x ∧ 0 < f x := by
  unfold Source.sum
  rw [weighted_pos_iff s.prob s.nn s.states f h]
  exact ⟨fun ⟨x, a, b, c⟩ => ⟨x, ⟨a, b⟩, c⟩, fun ⟨x, ⟨a, b⟩, c⟩ => ⟨x, a, b, c⟩⟩

theorem live_exists (s : Source K X) : ∃ x, Live s x := by
  have h : 0 < s.sum (fun _ => (1 : K)) := by rw [sum_one]; grind
  obtain ⟨x, hx, _⟩ := (sum_live_iff s _ (fun _ => by grind)).mp h
  exact ⟨x, hx⟩

/-- Independent product of two finite sources. -/
def prod (s : Source K X) (t : Source K Y) : Source K (X × Y) :=
  ⟨cross s.states t.states, fun z => s.prob z.1 * t.prob z.2,
    fun z => OrderedRing.mul_nonneg (s.nn z.1) (t.nn z.2), by
      rw [weighted_cross]
      have e : (fun _ : X => weighted t.prob t.states (fun _ => (1 : K))) = fun _ => 1 := by
        funext _; exact t.total
      rw [e]; exact s.total⟩

theorem sum_prod (s : Source K X) (t : Source K Y) (f : X × Y → K) :
    (prod s t).sum f = s.sum fun x => t.sum fun y => f (x, y) :=
  weighted_cross _ _ _ _ _

def natCastK : Nat → K
  | 0 => 0
  | n + 1 => natCastK n + 1

theorem natCastK_pos {n : Nat} (h : 0 < n) : (0 : K) < natCastK n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp only [natCastK]; grind
    | succ k =>
      have hk := ih (Nat.succ_pos k)
      show (0 : K) < natCastK (k + 1) + 1
      grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_const_ones (c : K) (xs : List X) :
    weighted (fun _ => c) xs (fun _ => 1) = natCastK xs.length * c := by
  induction xs with
  | nil => simp only [weighted, List.length_nil, natCastK]; grind
  | cons _ xs ih => simp only [weighted, List.length_cons, natCastK, ih]; grind

theorem positive_source (xs : List X) (pos : 0 < xs.length) :
    ∃ s : Source K X, s.states = xs ∧ ∀ x, 0 < s.prob x := by
  have hpos : (0 : K) < natCastK xs.length := natCastK_pos pos
  have hne : natCastK xs.length ≠ (0 : K) := by grind
  have hinv : (0 : K) < (natCastK xs.length)⁻¹ := by
    apply Classical.byContradiction
    intro no
    have hle : (natCastK xs.length)⁻¹ ≤ (0 : K) := by grind
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left hle (by grind : (0 : K) ≤ natCastK xs.length)
    have h1 : natCastK xs.length * (natCastK xs.length)⁻¹ = (1 : K) :=
      Field.mul_inv_cancel hne
    rw [h1] at hmul
    grind
  refine ⟨⟨xs, fun _ => (natCastK xs.length)⁻¹, fun _ => by grind, ?_⟩, rfl, fun _ => hinv⟩
  rw [weighted_const_ones]
  exact Field.mul_inv_cancel hne

-- Classical indicator of a proposition in `K`.
open Classical in
noncomputable def ind (P : Prop) : K := if P then 1 else 0

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ind_true {P : Prop} (h : P) : (ind P : K) = 1 := by simp [ind, h]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ind_false {P : Prop} (h : ¬ P) : (ind P : K) = 0 := by simp [ind, h]

theorem ind_nonneg (P : Prop) : (0 : K) ≤ ind P := by
  by_cases h : P
  · rw [ind_true h]; grind
  · rw [ind_false h]; grind

theorem ind_le_one (P : Prop) : (ind P : K) ≤ 1 := by
  by_cases h : P
  · rw [ind_true h]; grind
  · rw [ind_false h]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ite_ind (P : Prop) [Decidable P] : (if P then (1 : K) else 0) = ind P := by
  by_cases h : P <;> simp [ind, h]

theorem ind_pos {P : Prop} : (0 : K) < ind P ↔ P := by
  by_cases h : P
  · rw [ind_true h]; exact ⟨fun _ => h, fun _ => by grind⟩
  · rw [ind_false h]; exact ⟨fun _ => by grind, fun q => absurd q h⟩

end Sources

/-! === 2. The two causal structures and Conjecture 3 === -/

/-- A finite visible alphabet. -/
def Enum (α : Type) : Prop := ∃ xs : List α, ∀ x, x ∈ xs

theorem enum_bool : Enum Bool := ⟨[false, true], by decide⟩
theorem enum_three : Enum (Fin 3) := ⟨[0, 1, 2], by decide⟩

/-- An observational causal model assigns a set of realizable visible laws to each alphabet tuple. -/
abbrev Model (K : Type) :=
  ∀ (α β γ δ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ],
    (α × β × γ × δ → K) → Prop

section Profile
variable (G G' : Model K) (α β γ δ : Type)
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- `S` is a realizable support of `G` at `(α, β, γ, δ)`. -/
def Supp (S : α × β × γ × δ → Prop) : Prop :=
  ∃ p, G α β γ δ p ∧ ∀ x, 0 < p x ↔ S x

def SuppIncl : Prop := ∀ S, Supp G α β γ δ S → Supp G' α β γ δ S
def LawIncl : Prop := ∀ p, G α β γ δ p → G' α β γ δ p
end Profile

/-- The saturated structure: one hidden cause of all four visible nodes. Private errors are
absorbed in the hidden cause. -/
def saturated : Model K := fun α β γ δ _ _ _ _ p =>
  ∃ (X : Type) (s : Source K X) (out : X → α × β × γ × δ),
    ∀ x, s.sum (fun z => if out z = x then 1 else 0) = p x

/-- Definition 5 for Panel `(g)` of Figure 7.2:
arrows `A → B`, `B → C`, `B → D`, `C → D`; latents `U = {A, D}`, `V = {A, C}`,
`W = {B, C, D}`; independent private error at every visible node. -/
structure PanelG (K α β γ δ : Type) [Field K] [LE K] where
  U : Type
  V : Type
  W : Type
  EA : Type
  EB : Type
  EC : Type
  ED : Type
  u : Source K U
  v : Source K V
  w : Source K W
  ea : Source K EA
  eb : Source K EB
  ec : Source K EC
  ed : Source K ED
  A : U → V → EA → α
  B : α → W → EB → β
  C : β → V → W → EC → γ
  D : β → γ → U → W → ED → δ

section Laws
variable {α β γ δ : Type}

def PanelG.out (m : PanelG K α β γ δ) (w : m.W) (j : m.EB) (u : m.U) (i : m.EA) (l : m.ED)
    (v : m.V) (k : m.EC) : α × β × γ × δ :=
  let a := m.A u v i
  let b := m.B a w j
  let c := m.C b v w k
  (a, b, c, m.D b c u w l)

def PanelG.law [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (m : PanelG K α β γ δ) (x : α × β × γ × δ) : K :=
  m.w.sum fun w => m.eb.sum fun j => m.u.sum fun u => m.ea.sum fun i => m.ed.sum fun l =>
    m.v.sum fun v => m.ec.sum fun k => if m.out w j u i l v k = x then 1 else 0

end Laws

def panelG : Model K := fun α β γ δ _ _ _ _ p =>
  ∃ m : PanelG K α β γ δ, ∀ x, m.law x = p x

/-- Conjecture 3 as printed, for the pair `G`, `G'`: if some law is realizable by `G` and not by
`G'`, then some support is realizable by `G` and not by `G'`. -/
def Conjecture3 (G G' : Model K) : Prop :=
  (∃ (α β γ δ : Type) (_ : DecidableEq α) (_ : DecidableEq β) (_ : DecidableEq γ)
      (_ : DecidableEq δ), Enum α ∧ Enum β ∧ Enum γ ∧ Enum δ ∧ ¬ LawIncl G G' α β γ δ) →
  ∃ (α β γ δ : Type) (_ : DecidableEq α) (_ : DecidableEq β) (_ : DecidableEq γ)
      (_ : DecidableEq δ), Enum α ∧ Enum β ∧ Enum γ ∧ Enum δ ∧ ¬ SuppIncl G G' α β γ δ

/-- The equality reading: the same supports at all finite alphabets imply the same laws there. -/
def EqualityReading (G G' : Model K) : Prop :=
  (∀ (α β γ δ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ],
    Enum α → Enum β → Enum γ → Enum δ → ∀ S, Supp G α β γ δ S ↔ Supp G' α β γ δ S) →
  ∀ (α β γ δ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ],
    Enum α → Enum β → Enum γ → Enum δ → ∀ p, G α β γ δ p ↔ G' α β γ δ p

/-! === 3. The law `star`, and why panel (g) cannot realize it === -/

/-- `A ~ Unif({0,1,2})`, independent fair coin `B`; `(C,D) = (0,A)` if `B = false`, `(A,0)` if `B = true`. -/
def Good : Fin 3 × Bool × Fin 3 × Fin 3 → Prop
  | (a, false, c, d) => c = 0 ∧ d = a
  | (a, true, c, d) => c = a ∧ d = 0

instance : DecidablePred Good := fun ⟨a, b, c, d⟩ => by
  cases b <;> (simp only [Good]; infer_instance)

def star (x : Fin 3 × Bool × Fin 3 × Fin 3) : K :=
  if Good x then 1 / 6 else 0

-- Direct membership of the six-atom star law in saturated via a uniform Fin 6 source.
def sixth : Source K (Fin 6) :=
  ⟨[0, 1, 2, 3, 4, 5], fun _ => 1 / 6, by intro; grind, by simp only [weighted]; grind⟩

def starAtom : Fin 6 → Fin 3 × Bool × Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, false, 0, 0)
  | ⟨1, _⟩ => (1, false, 0, 1)
  | ⟨2, _⟩ => (2, false, 0, 2)
  | ⟨3, _⟩ => (0, true, 0, 0)
  | ⟨4, _⟩ => (1, true, 1, 0)
  | ⟨5, _⟩ => (2, true, 2, 0)

theorem star_in_saturated : saturated (K := K) (Fin 3) Bool (Fin 3) (Fin 3) star := by
  refine ⟨Fin 6, sixth, starAtom, ?_⟩
  rintro ⟨a, b, c, d⟩
  simp only [Source.sum, sixth, weighted, starAtom, star]
  revert a b c d
  have e : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  intro a b c d
  rcases e a with rfl | rfl | rfl <;> rcases e c with rfl | rfl | rfl <;>
    rcases e d with rfl | rfl | rfl <;> cases b <;> simp [Good] <;> grind

section Exclusion
variable {U V W : Type} (su : Source K U) (sv : Source K V) (sw : Source K W)
  (a : U → V → Fin 3)

noncomputable def pr (x : Fin 3) : K :=
  su.sum fun u => sv.sum fun v => ind (a u v = x)

def Row (x y : Fin 3) : Prop :=
  ∃ u v v', Live su u ∧ Live sv v ∧ Live sv v' ∧ a u v = x ∧ a u v' = y

def Col (x y : Fin 3) : Prop :=
  ∃ u u' v, Live su u ∧ Live su u' ∧ Live sv v ∧ a u v = x ∧ a u' v = y

/-- Elementary box bound (no square roots): `p + q ≤ 1` implies `p * q ≤ 1/4 < 1/3`. -/
theorem half_box (p q : K) (hp : 0 ≤ p) (hq : 0 ≤ q) (le : p + q ≤ 1)
    (h : 1 ≤ 3 * (p * q)) : False := by
  have s1 : 0 ≤ (p - q) * (p - q) := by
    by_cases t : 0 ≤ p - q
    · exact OrderedRing.mul_nonneg t t
    · have n : 0 ≤ q - p := by grind
      have := OrderedRing.mul_nonneg n n
      have e : (q - p) * (q - p) = (p - q) * (p - q) := by grind
      rw [← e]; exact this
  have s2 : (p + q) * (p + q) ≤ (p + q) * 1 :=
    OrderedRing.mul_le_mul_of_nonneg_left le (by grind)
  have e1 : (p - q) * (p - q) = (p + q) * (p + q) - 4 * (p * q) := by grind
  generalize (p + q) * (p + q) = m at *
  generalize p * q = r at *
  rw [e1] at s1
  grind

theorem no_box (p q : K) (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (h1 : 1 ≤ 3 * (p * q)) (h2 : 1 ≤ 3 * ((1 - p) * (1 - q))) : False := by
  by_cases le : p + q ≤ 1
  · exact half_box p q p0 q0 le h1
  · exact half_box (1 - p) (1 - q) (by grind) (by grind) (by grind) h2

/-- Any two labels of mass `1/3` under independent `(U, V)` share a live row or a live column. -/
theorem share {x y : Fin 3} (hx : 3 * pr su sv a x = 1) (hy : 3 * pr su sv a y = 1) :
    Row su sv a x y ∨ Col su sv a x y := by
  apply Classical.byContradiction
  intro no
  have nr : ¬ Row su sv a x y := fun h => no (.inl h)
  have nc : ¬ Col su sv a x y := fun h => no (.inr h)
  let f : U → K := fun u => ind (∃ v, Live sv v ∧ a u v = x)
  let g : V → K := fun v => ind (∃ u, Live su u ∧ a u v = x)
  have box : ∀ f' : U → K, ∀ g' : V → K,
      (su.sum fun u => sv.sum fun v => f' u * g' v) = su.sum f' * sv.sum g' := by
    intro f' g'
    simp only [sum_mul, sum_mul_right]
  have hp : pr su sv a x ≤ su.sum f * sv.sum g := by
    rw [← box]
    refine sum_le _ _ _ fun u hu => sum_le _ _ _ fun v hv => ?_
    by_cases e : a u v = x
    · have h1 : f u = 1 := ind_true ⟨v, hv, e⟩
      have h2 : g v = 1 := ind_true ⟨u, hu, e⟩
      rw [ind_true e, h1, h2]; grind
    · rw [ind_false e]
      exact OrderedRing.mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have comp : ∀ {Z : Type} (s : Source K Z) (h : Z → K),
      s.sum (fun z => 1 - h z) = 1 - s.sum h := by
    intro Z s h
    have e := sum_add s (fun z => 1 - h z) h
    have : (fun z => 1 - h z + h z) = fun _ => (1 : K) := by funext z; grind
    rw [this, sum_one] at e
    grind
  have hq : pr su sv a y ≤ (1 - su.sum f) * (1 - sv.sum g) := by
    rw [← comp, ← comp, ← box]
    refine sum_le _ _ _ fun u hu => sum_le _ _ _ fun v hv => ?_
    by_cases e : a u v = y
    · have h1 : f u = 0 := ind_false fun ⟨v', hv', e'⟩ => nr ⟨u, v', v, hu, hv', hv, e', e⟩
      have h2 : g v = 0 := ind_false fun ⟨u', hu', e'⟩ => nc ⟨u', u, v, hu', hu, hv, e', e⟩
      rw [ind_true e, h1, h2]; grind
    · rw [ind_false e]
      have h1 : f u ≤ 1 := ind_le_one _
      have h2 : g v ≤ 1 := ind_le_one _
      exact OrderedRing.mul_nonneg (by grind) (by grind)
  have unit : ∀ {Z : Type} (s : Source K Z) (P : Z → Prop),
      0 ≤ s.sum (fun z => (ind (P z) : K)) ∧ s.sum (fun z => (ind (P z) : K)) ≤ 1 := by
    intro Z s P
    constructor
    · have := sum_le s (fun _ => 0) (fun z => (ind (P z) : K)) (fun z _ => ind_nonneg _)
      rw [sum_const] at this; exact this
    · have := sum_le s (fun z => (ind (P z) : K)) (fun _ => 1) (fun z _ => ind_le_one _)
      rw [sum_const] at this; exact this
  obtain ⟨p0, p1⟩ := unit su _
  obtain ⟨q0, q1⟩ := unit sv _
  refine no_box (su.sum f) (sv.sum g) p0 p1 q0 q1 ?_ ?_
  · generalize su.sum f * sv.sum g = r at hp; grind
  · generalize (1 - su.sum f) * (1 - sv.sum g) = r at hq; grind

/-- Three binary fair coins cannot avoid pairwise agreement on every live `w`. -/
theorem no_plan (b : Fin 3 → W → Bool)
    (half : ∀ x, 2 * sw.sum (fun w => ind (b x w = false)) = 1)
    (apart : ∀ x y, x ≠ y → (∀ w, Live sw w → ¬ (b x w = false ∧ b y w = false)) ∨
      (∀ w, Live sw w → ¬ (b x w = true ∧ b y w = true))) : False := by
  have same : ∀ x y, x ≠ y → sw.sum (fun w => ind (b x w = b y w)) = (0 : K) := by
    intro x y ne
    have hx := half x; have hy := half y
    have ad := sum_add sw (fun w => ind (b x w = false)) (fun w => ind (b y w = false))
    rcases apart x y ne with h | h
    · have e := sum_add sw (fun w => ind (b x w = b y w))
        (fun w => ind (b x w = false) + ind (b y w = false))
      have one : sw.sum (fun w => ind (b x w = b y w) +
          (ind (b x w = false) + ind (b y w = false))) = (1 : K) := by
        rw [← sum_one sw]
        refine sum_congr _ _ _ fun w hw => ?_
        have := h w hw
        cases p : b x w <;> cases q : b y w <;> simp [p, q] at this <;> simp [ind] <;> grind
      grind
    · have e := sum_add sw (fun w => ind (b x w = b y w)) (fun _ => (1 : K))
      have one : sw.sum (fun w => ind (b x w = b y w) + (1 : K)) =
          sw.sum (fun w => ind (b x w = false) + ind (b y w = false)) := by
        refine sum_congr _ _ _ fun w hw => ?_
        have := h w hw
        cases p : b x w <;> cases q : b y w <;> simp [p, q] at this <;> simp [ind] <;> grind
      rw [sum_one] at e
      grind
  have h01 := same 0 1 (by decide)
  have h02 := same 0 2 (by decide)
  have h12 := same 1 2 (by decide)
  have e1 := sum_add sw (fun w => (ind (b 0 w = b 1 w) : K)) (fun w => ind (b 0 w = b 2 w))
  have e2 := sum_add sw (fun w => (ind (b 0 w = b 1 w) + ind (b 0 w = b 2 w) : K))
    (fun w => ind (b 1 w = b 2 w))
  have big : sw.sum (fun _ => (1 : K)) ≤ sw.sum (fun w =>
      ind (b 0 w = b 1 w) + ind (b 0 w = b 2 w) + ind (b 1 w = b 2 w)) := by
    refine sum_le _ _ _ fun w _ => ?_
    cases b 0 w <;> cases b 1 w <;> cases b 2 w <;> simp [ind] <;> grind
  rw [sum_one] at big
  grind

end Exclusion

theorem star_excluded : ¬ panelG (K := K) (Fin 3) Bool (Fin 3) (Fin 3) star := by
  rintro ⟨m, hm⟩
  let su := prod m.u (prod m.ea m.ed)
  let sv := prod m.v m.ec
  let sw := prod m.w m.eb
  let a : m.U × m.EA × m.ED → m.V × m.EC → Fin 3 := fun u v => m.A u.1 v.1 u.2.1
  let b : Fin 3 → m.W × m.EB → Bool := fun x w => m.B x w.1 w.2
  let c : Bool → m.V × m.EC → m.W × m.EB → Fin 3 := fun y v w => m.C y v.1 w.1 v.2
  let d : Bool → Fin 3 → m.U × m.EA × m.ED → m.W × m.EB → Fin 3 :=
    fun y z u w => m.D y z u.1 w.1 u.2.2
  let out := fun w u v => let x := a u v; let y := b x w; let z := c y v w; (x, y, z, d y z u w)
  have law : ∀ x, (sw.sum fun w => su.sum fun u => sv.sum fun v => (ind (out w u v = x) : K))
      = star x := by
    intro x
    rw [← hm x]
    simp only [sw, su, sv, sum_prod, PanelG.law, ite_ind]
    rfl
  have good : ∀ w u v, Live sw w → Live su u → Live sv v → Good (out w u v) := by
    intro w u v hw hu hv
    apply Classical.byContradiction
    intro no
    have pos : (0 : K) < star (out w u v) := by
      rw [← law (out w u v)]
      refine (sum_live_iff sw _ fun _ => sum_nonneg _ _ fun _ =>
        sum_nonneg _ _ fun _ => ind_nonneg _).mpr ⟨w, hw, ?_⟩
      refine (sum_live_iff su _ fun _ => sum_nonneg _ _ fun _ => ind_nonneg _).mpr ⟨u, hu, ?_⟩
      exact (sum_live_iff sv _ fun _ => ind_nonneg _).mpr ⟨v, hv, ind_pos.mpr rfl⟩
    simp only [star, no, if_false] at pos
    grind
  have split : ∀ x y, (sw.sum fun w => (ind (b x w = y) : K)) * pr su sv a x = 1 / 6 := by
    intro x y
    let t : Fin 3 × Bool × Fin 3 × Fin 3 := if y then (x, true, x, 0) else (x, false, 0, x)
    have ht : star (K := K) t = 1 / 6 := by cases y <;> simp [t, star, Good]
    rw [← ht, ← law t]
    have fac : (sw.sum fun w => (ind (b x w = y) : K)) * pr su sv a x =
        sw.sum fun w => su.sum fun u => sv.sum fun v => (ind (b x w = y) : K) * ind (a u v = x) := by
      simp only [pr, sum_mul, sum_mul_right]
    rw [fac]
    refine sum_congr _ _ _ fun w hw => sum_congr _ _ _ fun u hu => sum_congr _ _ _ fun v hv => ?_
    have g := good w u v hw hu hv
    by_cases h1 : a u v = x
    · by_cases h2 : b x w = y
      · rw [ind_true h2, ind_true h1]
        have eq : out w u v = t := by
          simp only [out, h1, h2] at g ⊢
          cases y <;> simp only [Good, t] at g ⊢ <;> (have ⟨g1, g2⟩ := g; rw [g1] at g2; simp [g1, g2])
        rw [ind_true eq]; grind
      · rw [ind_false h2]
        have ne : out w u v ≠ t := by
          intro eq; apply h2
          have := congrArg (fun z => z.2.1) eq
          cases y <;> simp only [out, h1, t] at this <;> exact this
        rw [ind_false ne]; grind
    · rw [ind_false h1]
      have ne : out w u v ≠ t := by
        intro eq; apply h1
        have := congrArg Prod.fst eq
        cases y <;> simp only [out, t] at this <;> exact this
      rw [ind_false ne]; grind
  have both : ∀ x, (sw.sum fun w => (ind (b x w = false) : K)) +
      (sw.sum fun w => (ind (b x w = true) : K)) = 1 := by
    intro x
    rw [← sum_add, ← sum_one sw]
    refine sum_congr _ _ _ fun w _ => ?_
    cases b x w <;> simp [ind] <;> grind
  have third : ∀ x, 3 * pr su sv a x = (1 : K) := by
    intro x
    have h0 := split x false; have h1 := split x true; have h := both x
    generalize (sw.sum fun w => (ind (b x w = false) : K)) = p at *
    generalize (sw.sum fun w => (ind (b x w = true) : K)) = q at *
    grind
  have half : ∀ x, 2 * sw.sum (fun w => (ind (b x w = false) : K)) = 1 := by
    intro x
    have h0 := split x false; have h := third x
    generalize (sw.sum fun w => (ind (b x w = false) : K)) = p at *
    grind
  refine no_plan sw b half fun x y ne => ?_
  rcases share su sv a (third x) (third y) with ⟨u, v, v', hu, hv, hv', ex, ey⟩ |
      ⟨u, u', v, hu, hu', hv, ex, ey⟩
  · refine .inl fun w hw ⟨bx, b'⟩ => ne ?_
    have h1 := good w u v hw hu hv
    have h2 := good w u v' hw hu hv'
    simp only [out, ex, ey, bx, b', Good] at h1 h2
    rw [h1.1] at h1; rw [h2.1] at h2
    exact h1.2.symm.trans h2.2
  · refine .inr fun w hw ⟨bx, b'⟩ => ne ?_
    have h1 := good w u v hw hu hv
    have h2 := good w u' v hw hu' hv
    simp only [out, ex, ey, bx, b', Good] at h1 h2
    exact h1.1.symm.trans h2.1

/-! === 4. Panel (g) realizes every finite nonempty support ===

This part uses no probabilities. The support is a finite list of events `s 0, …, s (n-1)`. -/

namespace Table

section Local
/-- A directed parent relation, and which independent hidden sources each node reads. -/
structure Shape (N L : Type) where
  parent : N → N → Prop
  reads : N → L → Prop

variable {N L : Type} (G : Shape N L) {X : N → Type} {n : Nat}
abbrev Assignment (X : N → Type) := (i : N) → X i
abbrev Grid (H : L → Type) := (l : L) → H l
abbrev Input (H : L → Type) (X : N → Type) (i : N) :=
  ((l : {l // G.reads i l}) → H l.val) × ((j : {j // G.parent i j}) → X j.val)

def input {H : L → Type} (i : N) (t : Grid H) (x : Assignment X) : Input G H X i :=
  (fun l => t l.val, fun j => x j.val)

/-- Some choice of events, one per value of the hidden sources, in which every node depends only
on its own sources and parents. -/
def Test (s : Fin n → Assignment X) : Prop :=
  ∃ r : (L → Fin n) → Fin n,
    (∀ e, s (r (fun _ => e)) = s e) ∧
    ∀ i t u, (∀ l, G.reads i l → t l = u l) →
      (∀ j, G.parent i j → s (r t) j = s (r u) j) →
      s (r t) i = s (r u) i

end Local

inductive Node where
  | a | b | c | d
open Node Classical

def arrows (i j : Node) : Prop :=
  match i with
  | a => False
  | b => j = a
  | c => j = b
  | d => j = b ∨ j = c

/-- Panel (g). Sources: 0 = {A, D}, 1 = {A, C}, 2 = {B, C, D}. -/
def G32 : Shape Node (Fin 3) := ⟨arrows, fun i l => match i with
  | a => l = 0 ∨ l = 1
  | b => l = 2
  | c => l = 1 ∨ l = 2
  | d => l = 0 ∨ l = 2⟩

section Support
variable {X : Node → Type} {n : Nat} (s : Fin n → Assignment X)

/-- Every event with the A value (the label) of `i` has the B value (the side) `y`. -/
def forced (i : Fin n) (y : X b) := ∀ j, s j a = s i a → s j b = y

/-- The label of `i` occurs with two or more B values. -/
def flex (i : Fin n) := ¬ forced s i (s i b)

/-- Label `v` has the C value `x` at side `y`. -/
def available (v : X a) (y : X b) (x : X c) :=
  ∃ i, s i a = v ∧ s i b = y ∧ s i c = x

/-- `x` is accepted at `y` by some label whose only B value is `y`. -/
def Public (y : X b) (x : X c) : Prop := ∃ f, forced s f y ∧ s f c = x

theorem public_available {y : X b} {x : X c} (h : Public s y x) :
    ∃ v, available s v y x := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨s f a,f,rfl,hf f rfl,e⟩

/-- A table shared by all plans. B sees the label and the plan, C sees B, the column and
the plan, and D recovers the label from B, C, the row and the plan.
The index types are arbitrary: only one row, column and plan per event is used. -/
theorem table_test {U V W : Type _} (cell : U → V → X a) (side : W → X a → X b)
    (out : W → X b → V → X c)
    (law : ∀ w u v, available s (cell u v) (side w (cell u v)) (out w (side w (cell u v)) v))
    (dec : ∀ w u v v', side w (cell u v) = side w (cell u v') →
      out w (side w (cell u v)) v = out w (side w (cell u v')) v' → cell u v = cell u v')
    (hit : ∀ k, ∃ w u v, cell u v = s k a ∧ side w (s k a) = s k b ∧ out w (s k b) v = s k c) :
    Test G32 s := by
  let pw := fun k => choose (hit k)
  let pu := fun k => choose (choose_spec (hit k))
  let pv := fun k => choose (choose_spec (choose_spec (hit k)))
  have hp (k) : cell (pu k) (pv k) = s k a ∧ side (pw k) (s k a) = s k b ∧
      out (pw k) (s k b) (pv k) = s k c := choose_spec (choose_spec (choose_spec (hit k)))
  -- The requested event if it matches, else any event with the same first three entries.
  let pick := fun (k : Fin n) (v : X a) (y : X b) (x : X c) =>
    if s k a = v ∧ s k b = y ∧ s k c = x then k else
    if e : available s v y x then choose e else k
  have hpick (k v y x) (e : available s v y x) :
      s (pick k v y x) a = v ∧ s (pick k v y x) b = y ∧ s (pick k v y x) c = x := by
    by_cases h : s k a = v ∧ s k b = y ∧ s k c = x
    · simp only [pick,if_pos h]; exact h
    · simp only [pick,if_neg h,dif_pos e]; exact choose_spec e
  let ca := fun t : Fin 3 → Fin n => cell (pu (t 0)) (pv (t 1))
  let cb := fun t : Fin 3 → Fin n => side (pw (t 2)) (ca t)
  let cc := fun t : Fin 3 → Fin n => out (pw (t 2)) (cb t) (pv (t 1))
  let r := fun t : Fin 3 → Fin n => pick (t 2) (ca t) (cb t) (cc t)
  have hr (t) : s (r t) a = ca t ∧ s (r t) b = cb t ∧ s (r t) c = cc t :=
    hpick _ _ _ _ (law _ _ _)
  refine ⟨r,?_,?_⟩
  · intro e
    obtain ⟨h1,h2,h3⟩ := hp e
    have ea : ca (fun _ => e) = s e a := h1
    have eb : cb (fun _ => e) = s e b := by simp only [cb,ea]; exact h2
    have ec : cc (fun _ => e) = s e c := by simp only [cc,eb]; exact h3
    show s (pick e _ _ _) = s e
    rw [ea,eb,ec]
    simp [pick]
  · intro i t u hl par
    cases i with
    | a => rw [(hr t).1,(hr u).1]; simp only [ca,hl 0 (Or.inl rfl),hl 1 (Or.inr rfl)]
    | b =>
      have h := par a rfl
      rw [(hr t).1,(hr u).1] at h
      rw [(hr t).2.1,(hr u).2.1]; simp only [cb,h,hl 2 rfl]
    | c =>
      have h := par b rfl
      rw [(hr t).2.1,(hr u).2.1] at h
      rw [(hr t).2.2,(hr u).2.2]; simp only [cc,h,hl 1 (Or.inl rfl),hl 2 (Or.inr rfl)]
    | d =>
      have h := par b (Or.inl rfl)
      have h' := par c (Or.inr rfl)
      rw [(hr t).2.1,(hr u).2.1] at h
      rw [(hr t).2.2,(hr u).2.2] at h'
      have e0 : t 0 = u 0 := hl 0 (Or.inl rfl)
      have e2 : t 2 = u 2 := hl 2 (Or.inr rfl)
      have ha : ca t = ca u := by
        simp only [cc,cb,ca,e0,e2] at h h' ⊢
        exact dec _ _ _ _ h h'
      show s (pick _ _ _ _) d = s (pick _ _ _ _) d
      rw [ha,h,h',e2]

/-- The label of `i` occurs at `y`. -/
def Uses (i : Fin n) (y : X b) : Prop := ∃ j, s j a = s i a ∧ s j b = y

theorem eraseDups_distinct {α : Type _} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | ind m ih =>
    cases l with
    | nil => simp
    | cons x l =>
      rw [List.eraseDups_cons,List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups],ih _ ?_ _ rfl⟩
      rw [← h]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A list without repetitions maps onto any nonempty list that is not longer. -/
theorem list_onto {α : Type _} (l m : List α) (nd : l.Nodup) (le : m.length ≤ l.length)
    (x0 : α) (h0 : x0 ∈ m) : ∃ f : α → α, (∀ t, f t ∈ m) ∧ ∀ x, x ∈ m → ∃ t, t ∈ l ∧ f t = x := by
  refine ⟨fun t => m.getD (l.idxOf t) x0,fun t => ?_,fun x hx => ?_⟩
  · by_cases q : l.idxOf t < m.length
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem q,Option.getD_some]
      exact List.getElem_mem q
    · simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt q),Option.getD_none]
      exact h0
  · obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    have hj' : j < l.length := Nat.lt_of_lt_of_le hj le
    refine ⟨l[j],List.getElem_mem hj',?_⟩
    simp only [nd.idxOf_getElem j hj',List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj,Option.getD_some]

theorem list_max {α : Type _} (m : α → Nat) (l : List α) :
    (∃ j, j ∈ l) → ∃ j, j ∈ l ∧ ∀ k, k ∈ l → m k ≤ m j := by
  induction l with
  | nil => rintro ⟨_,h⟩; cases h
  | cons x l ih =>
    intro _
    by_cases t : ∃ j, j ∈ l
    · obtain ⟨j,hl,hj⟩ := ih t
      by_cases q : m j ≤ m x
      · refine ⟨x,List.mem_cons_self,fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Nat.le_refl _
        · exact Nat.le_trans (hj k hk) q
      · refine ⟨j,List.mem_cons_of_mem _ hl,fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Nat.le_of_lt (Nat.lt_of_not_le q)
        · exact hj k hk
    · refine ⟨x,List.mem_cons_self,fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Nat.le_refl _
      · exact absurd ⟨k,hk⟩ t

/-- The only counting step. Some observed side `h` has public values that can be mapped onto
the public values of any other side that has some. -/
theorem home_side (e : Fin n) : ∃ (i : Fin n) (al : X b → X c → X c),
    ∀ y, (∃ x, Public s y x) → (∀ p, Public s y (al y p)) ∧
      ∀ x, Public s y x → ∃ p, Public s (s i b) p ∧ al y p = x := by
  let pubs := fun y : X b =>
    (((List.finRange n).filter fun i => decide (forced s i y)).map fun i => s i c).eraseDups
  have mem (y x) : x ∈ pubs y ↔ Public s y x := by
    simp only [pubs,List.mem_eraseDups,List.mem_map,List.mem_filter,List.mem_finRange,true_and,
      decide_eq_true_eq,Public]
  obtain ⟨i,_,hi⟩ := list_max (fun i => (pubs (s i b)).length) (List.finRange n)
    ⟨e,List.mem_finRange e⟩
  have one (y : X b) : ∃ f : X c → X c, (∃ x, Public s y x) → (∀ p, Public s y (f p)) ∧
      ∀ x, Public s y x → ∃ p, Public s (s i b) p ∧ f p = x := by
    by_cases h : ∃ x, Public s y x
    case neg => exact ⟨id,fun x => absurd x h⟩
    obtain ⟨x,hx⟩ := h
    have le : (pubs y).length ≤ (pubs (s i b)).length := by
      obtain ⟨f,hf,_⟩ := hx
      rw [← hf f rfl]; exact hi f (List.mem_finRange f)
    obtain ⟨f,h1,h2⟩ := list_onto _ _ (eraseDups_distinct _) le x ((mem y x).mpr hx)
    exact ⟨f,fun _ => ⟨fun p => (mem _ _).mp (h1 p),fun x hx =>
      (h2 x ((mem _ _).mpr hx)).imp fun p hp => ⟨(mem _ _).mp hp.1,hp.2⟩⟩⟩
  exact ⟨i,fun y => choose (one y),fun y => choose_spec (one y)⟩

/-- `x` is public at `y` and accepted there by every label that has the value `t` at `h`. -/
def Com (h : X b) (t : X c) (y : X b) (x : X c) : Prop :=
  Public s y x ∧ ∀ v, available s v h t → available s v y x

/-- Every label with the value `t` at `h` has exactly the common values at `y`. -/
def TightAt (h : X b) (t : X c) (y : X b) : Prop :=
  (∃ x, Com s h t y x) ∧ ∀ v, available s v h t → ∀ x, available s v y x → Com s h t y x

/-- Columns: a value `t` at `h` and values `vec` at some other sides. A guest is a label
that does not use `h`. -/
structure VCol (h : X b) (al : X b → X c → X c) where
  t : X c
  vec : X b → Option (X c)
  guest : Option (Fin n)
  off : vec h = none
  pub : Public s h t → (∀ y, vec y = none) ∨
    ∀ y, y ≠ h → (∃ x, Public s y x) → vec y = some (al y t)
  isPub : ∀ y x, vec y = some x → Public s y x
  held : ∃ v, available s v h t
  com : ¬ Public s h t → ∀ y x, vec y = some x → Com s h t y x
  tight : ¬ Public s h t → ∀ y, y ≠ h → TightAt s h t y → ∃ x, vec y = some x
  guestOk : ∀ g, guest = some g → flex s g ∧ ¬ Uses s g h ∧ ∀ y, vec y = none

/-- Rows: a choice of forced labels, at most one value `E` at `h` shown by the label of `u`,
at most one pair `phi` away from `h` shown by a forced label, and at most one guest. -/
structure VRow (h : X b) (al : X b → X c → X c) where
  fill : X b → X c → X a
  fillOk : ∀ y x, Public s y x → ∃ f, fill y x = s f a ∧ forced s f y ∧ s f c = x
  u : Fin n
  E : Option (X c)
  phi : Option (X b × X c)
  guest : Option (Fin n)
  acc : ∀ x, E = some x → available s (s u a) h x
  phiOk : ∀ p, phi = some p → p.1 ≠ h ∧ Public s p.1 p.2
  priv : ∀ x, E = some x → ¬ Public s h x → phi = none
  all : ∀ x, E = some x → Public s h x → phi = none → ∀ y, y ≠ h → Uses s u y →
    (∃ z, Public s y z) → available s (s u a) y (al y x)
  bad : ∀ x p, E = some x → Public s h x → phi = some p →
    p.2 = al p.1 x ∧ ¬ available s (s u a) p.1 p.2
  guestOk : ∀ g, guest = some g → phi = none

/-- Theorem 1(a) of the note, for tables of events. Panel (g) realizes every finite nonempty support, for every alphabet
and every number of events. The event `e` says that the support is nonempty. -/
theorem every_support (e : Fin n) : Test G32 s := by
  obtain ⟨i0,al,hal⟩ := home_side s e
  generalize hh : s i0 b = h at hal
  have forcedSide {f y y'} (hf : forced s f y) (u : Uses s f y') : y' = y := by
    obtain ⟨j,ja,jb⟩ := u
    exact jb.symm.trans (hf j ja)
  have usesOf {i : Fin n} {y x} (h : available s (s i a) y x) : Uses s i y :=
    h.elim fun j hj => ⟨j,hj.1,hj.2.1⟩
  -- Public values at h are never common elsewhere.
  have noCom {t y x} (p : Public s h t) (ne : y ≠ h) : ¬ Com s h t y x := by
    rintro ⟨_,q⟩
    obtain ⟨f,hf,rfl⟩ := p
    exact ne (forcedSide hf (usesOf (q _ ⟨f,rfl,hf f rfl,rfl⟩)))
  -- Plans: the requested label moves, and guests leave its side.
  have pl (w : Fin n) (v : X a) : ∃ y, (∀ i, s i a = v → Uses s i y) ∧ (v = s w a → y = s w b) ∧
      (v ≠ s w a → ∀ i, s i a = v → Uses s i h → y = h) ∧
      (v ≠ s w a → ∀ i, s i a = v → ¬ Uses s i h → flex s i → y ≠ s w b) := by
    by_cases ew : v = s w a
    · exact ⟨s w b,fun i hi => ⟨w,(hi.trans ew).symm,rfl⟩,fun _ => rfl,fun x => absurd ew x,
        fun x => absurd ew x⟩
    by_cases ex : ∃ i, s i a = v
    case neg =>
      exact ⟨h,fun i hi => absurd ⟨i,hi⟩ ex,fun x => absurd x ew,fun _ _ _ _ => rfl,
        fun _ i hi => absurd ⟨i,hi⟩ ex⟩
    obtain ⟨i,rfl⟩ := ex
    have move {j} (hj : s j a = s i a) {y} (u : Uses s i y) : Uses s j y :=
      u.elim fun k hk => ⟨k,hk.1.trans hj.symm,hk.2⟩
    by_cases uh : Uses s i h
    · exact ⟨h,fun j hj => move hj uh,fun x => absurd x ew,fun _ _ _ _ => rfl,
        fun _ j hj nu => absurd (move hj uh) nu⟩
    have back {j} (hj : s j a = s i a) (u : Uses s j h) : Uses s i h :=
      u.elim fun k hk => ⟨k,hk.1.trans hj,hk.2⟩
    by_cases q : ∃ j, s j a = s i a ∧ s j b ≠ s w b
    · obtain ⟨j,ja,jb⟩ := q
      exact ⟨s j b,fun k hk => move hk ⟨j,ja,rfl⟩,fun x => absurd x ew,
        fun _ k hk u => absurd (back hk u) uh,fun _ _ _ _ _ => jb⟩
    · have all : ∀ j, s j a = s i a → s j b = s w b := fun j hj =>
        Classical.byContradiction fun ne => q ⟨j,hj,ne⟩
      refine ⟨s i b,fun k hk => move hk ⟨i,rfl,rfl⟩,fun x => absurd x ew,
        fun _ k hk u => absurd (back hk u) uh,fun _ k hk _ fk => ?_⟩
      exact absurd (fun j hj => (all j (hj.trans hk)).trans (all k hk).symm) fk
  let side := fun w v => choose (pl w v)
  have hs (w v) : (∀ i, s i a = v → Uses s i (side w v)) ∧ (v = s w a → side w v = s w b) ∧
      (v ≠ s w a → ∀ i, s i a = v → Uses s i h → side w v = h) ∧
      (v ≠ s w a → ∀ i, s i a = v → ¬ Uses s i h → flex s i → side w v ≠ s w b) :=
    choose_spec (pl w v)
  -- What the moved label emits in a free column of value t.
  have mv (w : Fin n) (t : X c) : ∃ x, available s (s w a) (s w b) x ∧
      (¬ Com s h t (s w b) (s w c) → x = s w c) ∧
      ((∃ z, available s (s w a) (s w b) z ∧ ¬ Com s h t (s w b) z) →
        ¬ Com s h t (s w b) x) := by
    by_cases p : Com s h t (s w b) (s w c) ∧
        ∃ z, available s (s w a) (s w b) z ∧ ¬ Com s h t (s w b) z
    · obtain ⟨p,z,h1,h2⟩ := p
      exact ⟨z,h1,fun q => absurd p q,fun _ => h2⟩
    · exact ⟨s w c,⟨w,rfl,rfl,rfl⟩,fun _ => rfl,fun q r => p ⟨r,q⟩⟩
  let em := fun w t => choose (mv w t)
  have hem (w t) : available s (s w a) (s w b) (em w t) ∧
      (¬ Com s h t (s w b) (s w c) → em w t = s w c) ∧
      ((∃ z, available s (s w a) (s w b) z ∧ ¬ Com s h t (s w b) z) →
        ¬ Com s h t (s w b) (em w t)) := choose_spec (mv w t)
  let val := fun (i : Fin n) (y : X b) => if q : ∃ x, available s (s i a) y x then choose q else s e c
  have hval (i y) (u : Uses s i y) : available s (s i a) y (val i y) := by
    have q : ∃ x, available s (s i a) y x := u.elim fun j hj => ⟨s j c,j,hj.1,hj.2,rfl⟩
    simp only [val,dif_pos q]; exact choose_spec q
  let At := fun (w : Fin n) (y : X b) (col : VCol s h al) =>
    ∃ g, col.guest = some g ∧ side w (s g a) = y
  let out := fun (w : Fin n) (y : X b) (col : VCol s h al) =>
    if y = h then col.t else (col.vec y).getD
      (if q : At w y col then (if s (choose q) a = s w a then s w c else val (choose q) y)
        else em w col.t)
  have outHome (w col) : out w h col = col.t := if_pos rfl
  have outAt (w y col x) (ne : y ≠ h) (hv : col.vec y = some x) : out w y col = x := by
    simp only [out,if_neg ne,hv,Option.getD_some]
  have outFree (w y col) (ne : y ≠ h) (hv : col.vec y = none) (q : ¬ At w y col) :
      out w y col = em w col.t := by
    simp only [out,if_neg ne,hv,Option.getD_none,dif_neg q]
  have outGuest (w y) (col : VCol s h al) (g) (ne : y ≠ h) (hg : col.guest = some g)
      (hy : side w (s g a) = y) :
      out w y col = if s g a = s w a then s w c else val g y := by
    have q : At w y col := ⟨g,hg,hy⟩
    have eq : choose q = g := Option.some.inj ((choose_spec q).1.symm.trans hg)
    simp only [out,if_neg ne,(col.guestOk g hg).2.2 y,Option.getD_none,dif_pos q,eq]
  -- Stand-ins for a private value t in a row with the pair phi.
  let Pick := fun (phi : Option (X b × X c)) (t : X c) (g : Fin n) => available s (s g a) h t ∧
    ∀ y x, phi = some (y,x) → available s (s g a) y x →
      (∀ v, available s v h t → available s v y x) ∧
      ((∃ v z, available s v h t ∧ available s v y z ∧ ¬ Com s h t y z) →
        ∃ z, available s (s g a) y z ∧ ¬ Com s h t y z)
  have ev {v y x} (h : available s v y x) : ∃ i, s i a = v := h.elim fun i hi => ⟨i,hi.1⟩
  have pick (phi t) (ex : ∃ v, available s v h t) : ∃ g, Pick phi t g := by
    obtain ⟨v,hv⟩ := ex
    obtain ⟨g,rfl⟩ := ev hv
    cases phi with
    | none => exact ⟨g,hv,fun _ _ x => (by cases x)⟩
    | some p =>
      by_cases q : ∃ v, available s v h t ∧ ¬ available s v p.1 p.2
      · obtain ⟨v,h1,h2⟩ := q
        obtain ⟨g,rfl⟩ := ev h1
        exact ⟨g,h1,fun y x eq av => absurd av (by cases eq; exact h2)⟩
      have all : ∀ v, available s v h t → available s v p.1 p.2 := fun v hv =>
        Classical.byContradiction fun na => q ⟨v,hv,na⟩
      by_cases r : ∃ v z, available s v h t ∧ available s v p.1 z ∧ ¬ Com s h t p.1 z
      · obtain ⟨v,z,h1,h2,h3⟩ := r
        obtain ⟨g,rfl⟩ := ev h1
        exact ⟨g,h1,fun y x eq _ => by cases eq; exact ⟨all,fun _ => ⟨z,h2,h3⟩⟩⟩
      · exact ⟨g,hv,fun y x eq _ => by cases eq; exact ⟨all,fun x => absurd x r⟩⟩
  let stand := fun phi t => if q : ∃ g, Pick phi t g then choose q else e
  have hstand (phi t) (ex : ∃ v, available s v h t) : Pick phi t (stand phi t) := by
    have q := pick phi t ex
    simp only [stand,dif_pos q]; exact choose_spec q
  -- Cells.
  let top := fun (r : VRow s h al) (t : X c) => if r.E = some t then s r.u a else
    if Public s h t then r.fill h t else s (stand r.phi t) a
  let Hit := fun (r : VRow s h al) (col : VCol s h al) =>
    ∃ p, r.phi = some p ∧ col.vec p.1 = some p.2
  let Seen := fun (r : VRow s h al) (col : VCol s h al) =>
    ∃ g, r.guest = some g ∧ col.guest = some g
  let cell := fun (r : VRow s h al) (col : VCol s h al) =>
    if q : Seen r col then s (choose q) a else
    if q : Hit r col then r.fill (choose q).1 (choose q).2 else top r col.t
  have fillSide (w) (r : VRow s h al) (y x) (p : Public s y x) :
      side w (r.fill y x) = y ∧ available s (r.fill y x) y x := by
    obtain ⟨f,ef,hf,hc⟩ := r.fillOk y x p
    rw [ef]
    exact ⟨forcedSide hf ((hs w _).1 f rfl),f,rfl,hf f rfl,hc⟩
  have topHome (r : VRow s h al) (t) (ex : ∃ v, available s v h t) : available s (top r t) h t := by
    simp only [top]
    split
    · next q => exact r.acc t q
    · split
      · next p => exact (fillSide e r h t p).2
      · exact (hstand r.phi t ex).1
  let Entry := fun (w : Fin n) (r : VRow s h al) (l : X a) (y : X b) (x : X c) =>
    available s l y x ∧ ((y = h ∧ l = top r x) ∨ (y ≠ h ∧ r.phi = some (y,x) ∧ l = r.fill y x) ∨
      (y ≠ h ∧ l = s w a ∧ y = s w b ∧ (∃ i, s i a = l ∧ Uses s i h) ∧ r.phi ≠ some (y,x)) ∨
      (y ≠ h ∧ r.phi = none ∧ y = side w l ∧
        ∃ g, r.guest = some g ∧ l = s g a ∧ flex s g ∧ ¬ Uses s g h))
  have entry (w) (r : VRow s h al) (col : VCol s h al) :
      Entry w r (cell r col) (side w (cell r col)) (out w (side w (cell r col)) col) := by
    by_cases seen : Seen r col
    · have ce : cell r col = s (choose seen) a := by simp only [cell,dif_pos seen]
      obtain ⟨h1,h2⟩ := choose_spec seen
      obtain ⟨fg,ng,_⟩ := col.guestOk _ h2
      have us := (hs w (s (choose seen) a)).1 _ rfl
      have ne : side w (s (choose seen) a) ≠ h := fun q => ng (by rw [q] at us; exact us)
      rw [ce]
      refine ⟨?_,Or.inr (Or.inr (Or.inr ⟨ne,r.guestOk _ h1,rfl,_,h1,rfl,fg,ng⟩))⟩
      rw [outGuest w _ col _ ne h2 rfl]
      split
      · next q => rw [(hs w _).2.1 q,q]; exact ⟨w,rfl,rfl,rfl⟩
      · exact hval _ _ us
    by_cases hit : Hit r col
    · have ce : cell r col = r.fill (choose hit).1 (choose hit).2 := by
        simp only [cell,dif_neg seen,dif_pos hit]
      obtain ⟨h1,h2⟩ := choose_spec hit
      obtain ⟨ne,p⟩ := r.phiOk _ h1
      have hf := fillSide w r _ _ p
      rw [ce,hf.1,outAt w _ col _ ne h2]
      exact ⟨hf.2,Or.inr (Or.inl ⟨ne,h1,rfl⟩)⟩
    have ce : cell r col = top r col.t := by simp only [cell,dif_neg seen,dif_neg hit]
    rw [ce]
    have ht := topHome r col.t col.held
    by_cases eo : side w (top r col.t) = h
    · rw [eo,outHome]; exact ⟨ht,Or.inl ⟨rfl,rfl⟩⟩
    -- The label shown has been moved away from h.
    obtain ⟨i,hi⟩ := ev ht
    have ui : Uses s i h := usesOf (by rw [hi]; exact ht)
    have lw : top r col.t = s w a := Classical.byContradiction fun q =>
      eo ((hs w _).2.2.1 q i hi ui)
    have yw : side w (top r col.t) = s w b := (hs w _).2.1 lw
    have sf := (hs w _).1 i hi
    -- It is the label of the row, or the stand-in of a private column.
    have kind : (r.E = some col.t ∧ top r col.t = s r.u a) ∨
        (¬ Public s h col.t ∧ top r col.t = s (stand r.phi col.t) a) := by
      by_cases q : r.E = some col.t
      · exact Or.inl ⟨q,if_pos q⟩
      by_cases p : Public s h col.t
      · have : top r col.t = r.fill h col.t := (if_neg q).trans (if_pos p)
        rw [this] at eo
        exact absurd (fillSide w r _ _ p).1 eo
      · exact Or.inr ⟨p,(if_neg q).trans (if_neg p)⟩
    have hv' : ∀ y x, r.phi = some (y,x) → col.vec y ≠ some x := fun y x q q' => hit ⟨_,q,q'⟩
    generalize hl : top r col.t = l at *
    generalize hy : side w l = y at *
    cases hv : col.vec y with
    | some z =>
      rw [outAt w y col z eo hv]
      refine ⟨?_,Or.inr (Or.inr (Or.inl ⟨eo,lw,yw,⟨i,hi,ui⟩,fun q => hv' _ _ q hv⟩))⟩
      by_cases p : Public s h col.t
      · obtain ⟨q,q'⟩ := kind.resolve_right fun x => x.1 p
        rcases col.pub p with none' | full
        · rw [none' y] at hv; cases hv
        have hz : z = al y col.t :=
          Option.some.inj (hv.symm.trans (full y eo ⟨z,col.isPub y z hv⟩))
        cases hp : r.phi with
        | none =>
          rw [hz,q']
          exact r.all _ q p hp y eo (sf.elim fun k hk =>
            ⟨k,hk.1.trans (hi.trans q'),hk.2⟩) ⟨z,col.isPub y z hv⟩
        | some pr =>
          obtain ⟨h1,h2⟩ := r.phiOk _ hp
          refine absurd ?_ (hv' pr.1 pr.2 hp)
          rw [(r.bad _ _ q p hp).1]
          exact full _ h1 ⟨_,h2⟩
      · exact (col.com p y z hv).2 _ ht
    | none =>
      have na : ¬ At w y col := by
        rintro ⟨g,hg,gy⟩
        obtain ⟨fg,ng,_⟩ := col.guestOk g hg
        have ne : s g a ≠ s w a := fun q => ng (by
          obtain ⟨k,ka,kb⟩ := ui
          exact ⟨k,ka.trans (hi.trans (lw.trans q.symm)),kb⟩)
        exact (hs w _).2.2.2 ne g rfl ng fg (gy.trans yw)
      rw [outFree w y col eo hv na]
      have hm := hem w col.t
      rw [← lw,← yw] at hm
      refine ⟨hm.1,Or.inr (Or.inr (Or.inl ⟨eo,lw,yw,⟨i,hi,ui⟩,fun q => ?_⟩))⟩
      rcases kind with ⟨k1,k2⟩ | ⟨k1,k2⟩
      · by_cases p : Public s h col.t
        · refine (r.bad _ _ k1 p q).2 ?_
          rw [← k2]; exact hm.1
        · rw [r.priv _ k1 p] at q; cases q
      · -- A stand-in that accepts the pair phi: the pair is common, and the side is not tight.
        have hp := (hstand r.phi col.t col.held).2 _ _ q (by rw [← k2]; exact hm.1)
        have cm : Com s h col.t y (em w col.t) := ⟨(r.phiOk _ q).2,hp.1⟩
        apply hm.2.2 ?_ cm
        rw [k2]
        apply hp.2
        apply Classical.byContradiction
        intro none'
        have ti : TightAt s h col.t y := ⟨⟨_,cm⟩,fun v h1 x h2 =>
          Classical.byContradiction fun h3 => none' ⟨v,x,h1,h2,h3⟩⟩
        obtain ⟨x,hx⟩ := col.tight k1 y eo ti
        rw [hv] at hx; cases hx
  apply table_test s cell side out
  · exact fun w r col => (entry w r col).1
  · intro w r col col' eb ec
    have h1 := (entry w r col).2
    have h2 := (entry w r col').2
    rw [← ec,← eb] at h2
    generalize cell r col = l at *
    generalize cell r col' = l' at *
    generalize out w (side w l) col = x at *
    -- The moved label and a guest are at different sides.
    have apart (l l' : X a) (y : X b) (yw : y = s w b) (hl : l = s w a)
        (u : ∃ i, s i a = l ∧ Uses s i h) (hy : y = side w l')
        (g : ∃ g, r.guest = some g ∧ l' = s g a ∧ flex s g ∧ ¬ Uses s g h) : False := by
      obtain ⟨i,ia,k,ka,kb⟩ := u
      obtain ⟨g,_,rfl,fg,ng⟩ := g
      have ne : s g a ≠ s w a := fun q => ng ⟨k,ka.trans (ia.trans (hl.trans q.symm)),kb⟩
      exact (hs w _).2.2.2 ne g rfl ng fg (hy.symm.trans yw)
    rcases h1 with ⟨p,q⟩ | ⟨p,q,q'⟩ | ⟨p,q,q',q'',q3⟩ | ⟨p,q,q',q''⟩ <;>
      rcases h2 with ⟨p1,r1⟩ | ⟨p1,r1,r2⟩ | ⟨p1,r1,r2,r3,r4⟩ | ⟨p1,r1,r2,r3⟩
    · exact q.trans r1.symm
    · exact absurd p p1
    · exact absurd p p1
    · exact absurd p p1
    · exact absurd p1 p
    · exact q'.trans r2.symm
    · exact absurd q r4
    · rw [q] at r1; cases r1
    · exact absurd p1 p
    · exact absurd r1 q3
    · exact q.trans r1.symm
    · exact (apart _ _ _ q' q q'' eb r3).elim
    · exact absurd p1 p
    · rw [q] at r1; cases r1
    · exact (apart _ _ _ r2 r1 r3 q' q'').elim
    · obtain ⟨g,h1,h2,_⟩ := q''
      obtain ⟨g',h1',h2',_⟩ := r3
      cases Option.some.inj (h1.symm.trans h1')
      exact h2.trans h2'.symm
  · intro k
    let fill := fun (y : X b) (x : X c) =>
      if y = s k b ∧ x = s k c ∧ forced s k (s k b) then s k a else
      if h : Public s y x then s (choose h) a else s e a
    have hfill (y x) (h : Public s y x) : ∃ f, fill y x = s f a ∧ forced s f y ∧ s f c = x := by
      by_cases q : y = s k b ∧ x = s k c ∧ forced s k (s k b)
      · exact ⟨k,if_pos q,by rw [q.1]; exact q.2.2,q.2.1.symm⟩
      · exact ⟨choose h,(if_neg q).trans (dif_pos h),choose_spec h⟩
    have sideSelf : side k (s k a) = s k b := (hs k _).2.1 rfl
    have selfAv : available s (s k a) (s k b) (s k c) := ⟨k,rfl,rfl,rfl⟩
    -- A column with a public value and nothing fixed.
    let bare (t) (ht : Public s h t) : VCol s h al :=
      ⟨t,fun _ => none,none,rfl,fun _ => Or.inl fun _ => rfl,fun _ _ x => (by cases x),
        public_available s ht,fun np => absurd ht np,fun np => absurd ht np,
        fun _ x => (by cases x)⟩
    by_cases fk : flex s k
    · by_cases uh : Uses s k h
      · -- A row that shows k in every column with the public value t and nothing fixed.
        have pubRow (t) (at' : available s (s k a) h t) (pt : Public s h t) :
            ∃ r, cell r (bare t pt) = s k a := by
          have : ∃ phi : Option (X b × X c), (∀ p, phi = some p → p.1 ≠ h ∧ Public s p.1 p.2 ∧
              p.2 = al p.1 t ∧ ¬ available s (s k a) p.1 p.2) ∧ (phi = none → ∀ y, y ≠ h →
              Uses s k y → (∃ z, Public s y z) → available s (s k a) y (al y t)) := by
            by_cases q : ∃ y, y ≠ h ∧ (∃ z, Public s y z) ∧ ¬ available s (s k a) y (al y t)
            · obtain ⟨y,h1,h2,h3⟩ := q
              exact ⟨some (y,al y t),fun p hp => by
                cases hp; exact ⟨h1,(hal y h2).1 t,rfl,h3⟩,fun x => (by cases x)⟩
            · exact ⟨none,fun _ x => (by cases x),fun _ y h1 _ h2 =>
                Classical.byContradiction fun h3 => q ⟨y,h1,h2,h3⟩⟩
          obtain ⟨phi,h1,h2⟩ := this
          let r : VRow s h al := ⟨fill,hfill,k,some t,phi,none,
            fun x hx => by cases hx; exact at',fun p hp => ⟨(h1 p hp).1,(h1 p hp).2.1⟩,
            fun x hx np => by cases hx; exact absurd pt np,
            fun x hx _ => by cases hx; exact h2,
            fun x p hx _ hp => by cases hx; exact (h1 p hp).2.2,fun _ x => (by cases x)⟩
          refine ⟨r,?_⟩
          have n1 : ¬ Seen r (bare t pt) := by rintro ⟨_,x,_⟩; cases x
          have n2 : ¬ Hit r (bare t pt) := by rintro ⟨_,_,x⟩; cases x
          simp only [cell,dif_neg n1,dif_neg n2]
          exact if_pos rfl
        -- A row that shows k in every column with the private value t.
        have privRow (t) (at' : available s (s k a) h t) (np : ¬ Public s h t) :
            ∃ r, ∀ col : VCol s h al, col.t = t → cell r col = s k a := by
          let r : VRow s h al := ⟨fill,hfill,k,some t,none,none,
            fun x hx => by cases hx; exact at',fun _ x => (by cases x),fun _ _ _ => rfl,
            fun x hx p => by cases hx; exact absurd p np,
            fun _ _ _ _ x => (by cases x),fun _ x => (by cases x)⟩
          refine ⟨r,fun col hc => ?_⟩
          have n1 : ¬ Seen r col := by rintro ⟨_,x,_⟩; cases x
          have n2 : ¬ Hit r col := by rintro ⟨_,x,_⟩; cases x
          simp only [cell,dif_neg n1,dif_neg n2,hc]
          exact if_pos rfl
        -- A column with the private value t that fixes the tight sides and one more pair.
        have privCol (t) (at' : available s (s k a) h t) (np : ¬ Public s h t) :
            ∃ col : VCol s h al, col.t = t ∧ col.guest = none ∧
              (s k b ≠ h → Com s h t (s k b) (s k c) → col.vec (s k b) = some (s k c)) ∧
              (¬ Com s h t (s k b) (s k c) → col.vec (s k b) = none) := by
          let vec := fun y => if y = h then none else
            if y = s k b ∧ Com s h t (s k b) (s k c) then some (s k c) else
            if q : TightAt s h t y then some (choose q.1) else none
          have vc (y x) (hx : vec y = some x) : Com s h t y x := by
            by_cases q0 : y = h
            · simp only [vec,if_pos q0] at hx; cases hx
            by_cases q1 : y = s k b ∧ Com s h t (s k b) (s k c)
            · simp only [vec,if_neg q0,if_pos q1] at hx; cases hx
              rw [q1.1]; exact q1.2
            by_cases q2 : TightAt s h t y
            · simp only [vec,if_neg q0,if_neg q1,dif_pos q2] at hx; cases hx
              exact choose_spec q2.1
            · simp only [vec,if_neg q0,if_neg q1,dif_neg q2] at hx; cases hx
          refine ⟨⟨t,vec,none,if_pos rfl,fun p => absurd p np,fun y x hx => (vc y x hx).1,
            ⟨_,at'⟩,fun _ => vc,fun _ y ne ti => ?_,fun _ x => (by cases x)⟩,rfl,rfl,?_,?_⟩
          · by_cases q1 : y = s k b ∧ Com s h t (s k b) (s k c)
            · exact ⟨_,(if_neg ne).trans (if_pos q1)⟩
            · exact ⟨_,(if_neg ne).trans ((if_neg q1).trans (dif_pos ti))⟩
          · exact fun ne cm => (if_neg ne).trans (if_pos ⟨rfl,cm⟩)
          · intro nc
            by_cases q0 : s k b = h
            · exact if_pos q0
            · exact (if_neg q0).trans ((if_neg fun q => nc q.2).trans
                (dif_neg fun ti => nc (ti.2 _ at' _ selfAv)))
        by_cases eo : s k b = h
        · have at' : available s (s k a) h (s k c) := eo ▸ selfAv
          by_cases p : Public s h (s k c)
          · obtain ⟨r,hr⟩ := pubRow _ at' p
            exact ⟨k,r,bare _ p,hr,sideSelf,by rw [eo]; exact outHome k _⟩
          · obtain ⟨r,hr⟩ := privRow _ at' p
            obtain ⟨col,hc,_⟩ := privCol _ at' p
            exact ⟨k,r,col,hr col hc,sideSelf,by rw [eo]; exact (outHome k _).trans hc⟩
        · have noGuest (col : VCol s h al) (hg : col.guest = none) : ¬ At k (s k b) col := by
            rintro ⟨_,x,_⟩; rw [hg] at x; cases x
          by_cases q : ∃ t, available s (s k a) h t ∧ Public s h t
          · obtain ⟨t,at',p⟩ := q
            obtain ⟨r,hr⟩ := pubRow t at' p
            refine ⟨k,r,bare t p,hr,sideSelf,?_⟩
            rw [outFree k _ _ eo rfl (noGuest _ rfl)]
            exact (hem k t).2.1 (noCom p eo)
          · obtain ⟨j,ja,jb⟩ := uh
            have at' : available s (s k a) h (s j c) := ⟨j,ja,jb,rfl⟩
            have np : ¬ Public s h (s j c) := fun p => q ⟨_,at',p⟩
            obtain ⟨r,hr⟩ := privRow _ at' np
            obtain ⟨col,hc,hg,h1,h2⟩ := privCol _ at' np
            refine ⟨k,r,col,hr col hc,sideSelf,?_⟩
            by_cases cm : Com s h (s j c) (s k b) (s k c)
            · exact outAt k _ col _ eo (h1 eo cm)
            · rw [outFree k _ col eo (h2 cm) (noGuest col hg),hc]
              exact (hem k _).2.1 cm
      · -- A label that does not use h is shown in its guest column.
        have t0 : ∃ t, (∃ v, available s v h t) ∧
            (Public s h t ∨ ∀ y x, ¬ Public s y x) := by
          by_cases q : ∃ t, Public s h t
          · obtain ⟨t,ht⟩ := q
            exact ⟨t,public_available s ht,Or.inl ht⟩
          · exact ⟨s i0 c,⟨_,i0,rfl,hh,rfl⟩,Or.inr fun y x p =>
              q (((hal y ⟨x,p⟩).2 x p).imp fun _ hp => hp.1)⟩
        obtain ⟨t,held,ht⟩ := t0
        let col : VCol s h al := ⟨t,fun _ => none,some k,rfl,fun _ => Or.inl fun _ => rfl,
          fun _ _ x => (by cases x),held,fun _ _ _ x => (by cases x),
          fun np y _ ti => ti.1.elim fun x hx => absurd hx.1 (ht.resolve_left np y x),
          fun g hg => by cases hg; exact ⟨fk,uh,fun _ => rfl⟩⟩
        let r : VRow s h al := ⟨fill,hfill,k,none,none,some k,fun _ x => (by cases x),
          fun _ x => (by cases x),fun _ x => (by cases x),fun _ x => (by cases x),
          fun _ _ x => (by cases x),fun _ _ => rfl⟩
        have q : Seen r col := ⟨k,rfl,rfl⟩
        have eq : choose q = k := (Option.some.inj (choose_spec q).1).symm
        refine ⟨k,r,col,by simp only [cell,dif_pos q,eq],sideSelf,?_⟩
        rw [outGuest k _ col k (fun x => uh ⟨k,rfl,x⟩) rfl sideSelf]
        exact if_pos rfl
    · -- Forced events.
      have fu : forced s k (s k b) := Classical.not_not.mp fk
      have pk : Public s (s k b) (s k c) := ⟨k,fu,rfl⟩
      have fself : fill (s k b) (s k c) = s k a := if_pos ⟨rfl,rfl,fu⟩
      by_cases eo : s k b = h
      · have pt : Public s h (s k c) := eo ▸ pk
        let r : VRow s h al := ⟨fill,hfill,k,none,none,none,fun _ x => (by cases x),
          fun _ x => (by cases x),fun _ x => (by cases x),fun _ x => (by cases x),
          fun _ _ x => (by cases x),fun _ _ => rfl⟩
        refine ⟨k,r,bare _ pt,?_,sideSelf,by rw [eo]; exact outHome k _⟩
        have n1 : ¬ Seen r (bare _ pt) := by rintro ⟨_,x,_⟩; cases x
        have n2 : ¬ Hit r (bare _ pt) := by rintro ⟨_,x,_⟩; cases x
        simp only [cell,dif_neg n1,dif_neg n2]
        have n3 : r.E ≠ some (s k c) := fun x => (by cases x)
        refine (if_neg n3).trans ((if_pos pt).trans ?_)
        show fill h (s k c) = _
        rw [← eo]; exact fself
      · obtain ⟨p,hp,ap⟩ := (hal _ ⟨_,pk⟩).2 _ pk
        let vec := fun y => if y ≠ h ∧ ∃ x, Public s y x then some (al y p) else none
        have hv : vec (s k b) = some (s k c) := by
          rw [← ap]; exact if_pos ⟨eo,_,pk⟩
        have vp (y x) (hx : vec y = some x) : Public s y x := by
          by_cases q : y ≠ h ∧ ∃ x, Public s y x
          · simp only [vec,if_pos q] at hx; cases hx; exact (hal y q.2).1 p
          · simp only [vec,if_neg q] at hx; cases hx
        let col : VCol s h al := ⟨p,vec,none,if_neg fun x => x.1 rfl,
          fun _ => Or.inr fun y h1 h2 => if_pos ⟨h1,h2⟩,vp,
          public_available s hp,fun np => absurd hp np,fun np => absurd hp np,
          fun _ x => (by cases x)⟩
        let r : VRow s h al := ⟨fill,hfill,k,none,some (s k b,s k c),none,
          fun _ x => (by cases x),fun q hq => by cases hq; exact ⟨eo,pk⟩,
          fun _ x => (by cases x),fun _ x => (by cases x),fun _ _ x => (by cases x),
          fun _ x => (by cases x)⟩
        refine ⟨k,r,col,?_,sideSelf,outAt k _ col _ eo hv⟩
        have n1 : ¬ Seen r col := by rintro ⟨_,x,_⟩; cases x
        have q : Hit r col := ⟨_,rfl,hv⟩
        have eq : choose q = (s k b,s k c) := (Option.some.inj (choose_spec q).1).symm
        simp only [cell,dif_neg n1,dif_pos q,eq]
        exact fself

/-- The same for a set `S` of assignments given by a finite list. The model has three
independent latents with the finite range `Fin m`, which the shape `G32` gives to A and D, to
A and C, and to B, C and D. Every node is a function of its latents and its parents, and the
outputs over all latent values are exactly the members of `S`. -/
theorem every_finite_support (S : Assignment X → Prop) (l : List (Assignment X))
    (hl : ∀ x, S x ↔ x ∈ l) (ne : ∃ x, S x) :
    ∃ (m : Nat) (out : Grid (fun _ : Fin 3 => Fin m) → Assignment X)
      (f : (i : Node) → Input G32 (fun _ => Fin m) X i → X i),
      (∀ t i, f i (input G32 i t (out t)) = out t i) ∧ ∀ x, (∃ t, out t = x) ↔ S x := by
  obtain ⟨x0,h0⟩ := ne
  obtain ⟨j0,hj0,_⟩ := List.getElem_of_mem ((hl x0).mp h0)
  let s : Fin l.length → Assignment X := fun i => l[i]
  obtain ⟨r,diag,locality⟩ := every_support s ⟨j0,hj0⟩
  let out := fun t : Grid (fun _ : Fin 3 => Fin l.length) => s (r t)
  have node (i : Node) : ∃ f : Input G32 (fun _ => Fin l.length) X i → X i,
      ∀ t, f (input G32 i t (out t)) = out t i := by
    have loc : ∀ t u, input G32 i t (out t) = input G32 i u (out u) → out t i = out u i := ?_
    · refine ⟨fun q => if e : ∃ t, input G32 i t (out t) = q then out (choose e) i else x0 i,
        fun t => ?_⟩
      have e : ∃ u, input G32 i u (out u) = input G32 i t (out t) := ⟨t,rfl⟩
      simp only [dif_pos e]
      exact loc _ _ (choose_spec e)
    intro t u eq
    apply locality
    · intro k hk
      exact congrFun (congrArg Prod.fst eq) ⟨k,hk⟩
    · intro j hj
      exact congrFun (congrArg Prod.snd eq) ⟨j,hj⟩
  refine ⟨l.length,out,fun i => choose (node i),fun t i => choose_spec (node i) t,fun x => ?_⟩
  rw [hl]
  constructor
  · rintro ⟨t,rfl⟩
    exact List.getElem_mem (r t).isLt
  · intro hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    exact ⟨fun _ => ⟨j,hj⟩,diag ⟨j,hj⟩⟩

end Support
end Table

/-! === 5. From tables to laws of panel (g) === -/

theorem full_source {T : Type} (en : Enum T) (t : T) : ∃ s : Source K T, ∀ x, Live s x := by
  obtain ⟨xs, h⟩ := en
  obtain ⟨s, e, p⟩ := positive_source (K := K) xs (List.length_pos_of_mem (h t))
  exact ⟨s, fun x => ⟨e ▸ h x, p x⟩⟩

theorem enum_events {α β γ δ : Type} (S : α × β × γ × δ → Prop) (ha : Enum α) (hb : Enum β) (hc : Enum γ)
    (hd : Enum δ) : Enum {x // S x} := by
  classical
  obtain ⟨as, ha⟩ := ha; obtain ⟨bs, hb⟩ := hb; obtain ⟨cs, hc⟩ := hc; obtain ⟨ds, hd⟩ := hd
  refine ⟨(cross as (cross bs (cross cs ds))).filterMap
    (fun x => if h : S x then some ⟨x, h⟩ else none), ?_⟩
  rintro ⟨⟨a, b, c, d⟩, h⟩
  rw [List.mem_filterMap]
  exact ⟨(a, b, c, d), mem_cross (ha a) (mem_cross (hb b) (mem_cross (hc c) (hd d))), by simp [h]⟩

/-- The four alphabets as one family over the nodes. -/
abbrev Alph (α β γ δ : Type) : Table.Node → Type
  | .a => α
  | .b => β
  | .c => γ
  | .d => δ

/-- An outcome as an assignment to the nodes. -/
def toAsg {α β γ δ : Type} (x : α × β × γ × δ) : Table.Assignment (Alph α β γ δ)
  | .a => x.1
  | .b => x.2.1
  | .c => x.2.2.1
  | .d => x.2.2.2

def ofAsg {α β γ δ : Type} (x : Table.Assignment (Alph α β γ δ)) : α × β × γ × δ :=
  (x .a,x .b,x .c,x .d)

theorem toAsg_ofAsg {α β γ δ : Type} (x : Table.Assignment (Alph α β γ δ)) :
    toAsg (ofAsg x) = x := by
  funext i; cases i <;> rfl

/-- Values of the three latents: `u` for A and D, `v` for A and C, `w` for B, C and D. -/
def latents {m : Nat} (u v w : Fin m) : Table.Grid (fun _ : Fin 3 => Fin m) :=
  fun l => if l = 0 then u else if l = 1 then v else w

theorem latents_eta {m : Nat} (t : Table.Grid (fun _ : Fin 3 => Fin m)) :
    latents (t 0) (t 1) (t 2) = t := by
  funext l
  have h : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
  rcases h l with rfl | rfl | rfl <;> rfl

/-- A node sees only its own latents and parents. -/
theorem input_congr {N L : Type} {G : Table.Shape N L} {X : N → Type} {H : L → Type}
    (i : N) {t t' : Table.Grid H} {x x' : Table.Assignment X}
    (h : ∀ l, G.reads i l → t l = t' l) (h' : ∀ j, G.parent i j → x j = x' j) :
    Table.input G i t x = Table.input G i t' x' :=
  Prod.ext (funext fun l => h l.val l.property) (funext fun j => h' j.val j.property)

/-- An outcome has positive probability exactly if some positive source values give it. -/
theorem panelG_law_pos {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] (m : PanelG K α β γ δ) (x : α × β × γ × δ) :
    0 < m.law x ↔ ∃ w j u i l v k, Live m.w w ∧ Live m.eb j ∧ Live m.u u ∧ Live m.ea i ∧
      Live m.ed l ∧ Live m.v v ∧ Live m.ec k ∧ m.out w j u i l v k = x := by
  simp only [PanelG.law,ite_ind]
  have n7 : ∀ w j u i l v k, (0 : K) ≤ ind (m.out w j u i l v k = x) :=
    fun _ _ _ _ _ _ _ => ind_nonneg _
  have n6 := fun w j u i l v => sum_nonneg m.ec _ (n7 w j u i l v)
  have n5 := fun w j u i l => sum_nonneg m.v _ (n6 w j u i l)
  have n4 := fun w j u i => sum_nonneg m.ed _ (n5 w j u i)
  have n3 := fun w j u => sum_nonneg m.ea _ (n4 w j u)
  have n2 := fun w j => sum_nonneg m.u _ (n3 w j)
  have n1 := fun w => sum_nonneg m.eb _ (n2 w)
  constructor
  · intro h
    obtain ⟨w,hw,h⟩ := (sum_live_iff m.w _ n1).mp h
    obtain ⟨j,hj,h⟩ := (sum_live_iff m.eb _ (n2 w)).mp h
    obtain ⟨u,hu,h⟩ := (sum_live_iff m.u _ (n3 w j)).mp h
    obtain ⟨i,hi,h⟩ := (sum_live_iff m.ea _ (n4 w j u)).mp h
    obtain ⟨l,hl,h⟩ := (sum_live_iff m.ed _ (n5 w j u i)).mp h
    obtain ⟨v,hv,h⟩ := (sum_live_iff m.v _ (n6 w j u i l)).mp h
    obtain ⟨k,hk,h⟩ := (sum_live_iff m.ec _ (n7 w j u i l v)).mp h
    exact ⟨w,j,u,i,l,v,k,hw,hj,hu,hi,hl,hv,hk,ind_pos.mp h⟩
  · rintro ⟨w,j,u,i,l,v,k,hw,hj,hu,hi,hl,hv,hk,h⟩
    exact (sum_live_iff m.w _ n1).mpr ⟨w,hw,(sum_live_iff m.eb _ (n2 w)).mpr ⟨j,hj,
      (sum_live_iff m.u _ (n3 w j)).mpr ⟨u,hu,(sum_live_iff m.ea _ (n4 w j u)).mpr ⟨i,hi,
      (sum_live_iff m.ed _ (n5 w j u i)).mpr ⟨l,hl,(sum_live_iff m.v _ (n6 w j u i l)).mpr ⟨v,hv,
      (sum_live_iff m.ec _ (n7 w j u i l v)).mpr ⟨k,hk,ind_pos.mpr h⟩⟩⟩⟩⟩⟩⟩

/-- Theorem 1(a) of the note, for laws: every nonempty set of outcomes on finite alphabets is the support of
a law of panel (g), Definition 5. -/
theorem panelG_every_support {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] (ha : Enum α) (hb : Enum β) (hc : Enum γ) (hd : Enum δ)
    (S : α × β × γ × δ → Prop) (ne : ∃ x, S x) : Supp (panelG (K := K)) α β γ δ S := by
  obtain ⟨x0,h0⟩ := ne
  obtain ⟨ys,hys⟩ := enum_events S ha hb hc hd
  let list := ys.map fun y => toAsg y.val
  have hlist (x : Table.Assignment (Alph α β γ δ)) : S (ofAsg x) ↔ x ∈ list := by
    simp only [list,List.mem_map]
    constructor
    · intro h; exact ⟨⟨ofAsg x,h⟩,hys _,toAsg_ofAsg x⟩
    · rintro ⟨y,_,rfl⟩; exact y.property
  obtain ⟨m,out,f,loc,img⟩ := Table.every_finite_support (fun x => S (ofAsg x)) list hlist
    ⟨toAsg x0,h0⟩
  obtain ⟨t0,_⟩ := (img (toAsg x0)).mpr h0
  let z : Fin m := t0 0
  obtain ⟨s,hs⟩ := full_source (K := K) (T := Fin m)
    ⟨List.finRange m,fun x => List.mem_finRange x⟩ z
  obtain ⟨one,h1⟩ := full_source (K := K) (T := Unit) ⟨[()],fun _ => List.mem_singleton.mpr rfl⟩ ()
  obtain ⟨a0,b0,c0,d0⟩ := x0
  let g : PanelG K α β γ δ :=
    { U := Fin m, V := Fin m, W := Fin m, EA := Unit, EB := Unit, EC := Unit, ED := Unit
      u := s, v := s, w := s, ea := one, eb := one, ec := one, ed := one
      A := fun u v _ => f .a (Table.input _ .a (latents u v z) (toAsg (a0,b0,c0,d0)))
      B := fun a w _ => f .b (Table.input _ .b (latents z z w) (toAsg (a,b0,c0,d0)))
      C := fun b v w _ => f .c (Table.input _ .c (latents z v w) (toAsg (a0,b,c0,d0)))
      D := fun b c u w _ => f .d (Table.input _ .d (latents u z w) (toAsg (a0,b,c,d0))) }
  have go (u v w : Fin m) (j i l k : Unit) :
      g.out w j u i l v k = ofAsg (out (latents u v w)) := by
    have ea : g.A u v i = out (latents u v w) .a := by
      rw [← loc]
      refine congrArg _ (input_congr _ (fun l hl => ?_) fun j hj => ?_)
      · rcases hl with rfl | rfl <;> rfl
      · exact False.elim hj
    have eb : g.B (out (latents u v w) .a) w j = out (latents u v w) .b := by
      rw [← loc _ .b]
      refine congrArg _ (input_congr _ (fun l hl => ?_) fun j hj => ?_)
      · cases hl; rfl
      · cases hj; rfl
    have ec : g.C (out (latents u v w) .b) v w k = out (latents u v w) .c := by
      rw [← loc _ .c]
      refine congrArg _ (input_congr _ (fun l hl => ?_) fun j hj => ?_)
      · rcases hl with rfl | rfl <;> rfl
      · cases hj; rfl
    have ed : g.D (out (latents u v w) .b) (out (latents u v w) .c) u w l =
        out (latents u v w) .d := by
      rw [← loc _ .d]
      refine congrArg _ (input_congr _ (fun l hl => ?_) fun j hj => ?_)
      · rcases hl with rfl | rfl <;> rfl
      · rcases hj with rfl | rfl <;> rfl
    simp only [PanelG.out,ea,eb,ec,ed,ofAsg]
  refine ⟨g.law,⟨g,fun _ => rfl⟩,fun x => ?_⟩
  rw [panelG_law_pos]
  constructor
  · rintro ⟨w,j,u,i,l,v,k,_,_,_,_,_,_,_,rfl⟩
    rw [go]; exact (img _).mp ⟨_,rfl⟩
  · intro hx
    obtain ⟨t,ht⟩ := (img (toAsg x)).mpr hx
    refine ⟨t 2,(),t 0,(),(),t 1,(),hs _,h1 _,hs _,h1 _,h1 _,hs _,h1 _,?_⟩
    rw [go,latents_eta,ht]; rfl

-- Every support of the saturated model is nonempty, and every nonempty support
-- on finite visible alphabets is realized by the saturated model.
theorem saturated_supp_nonempty {α β γ δ : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ] (S : α × β × γ × δ → Prop)
    (hS : Supp (saturated (K := K)) α β γ δ S) : ∃ x, S x := by
  obtain ⟨p, ⟨X, s, out, hp⟩, hs⟩ := hS
  obtain ⟨z, hz⟩ := live_exists s
  refine ⟨out z, (hs (out z)).mp ?_⟩
  rw [← hp (out z)]
  have nn : ∀ t : X, (0 : K) ≤ if out t = out z then 1 else 0 := by
    intro t; rw [ite_ind]; exact ind_nonneg _
  rw [sum_live_iff s _ nn]
  refine ⟨z, hz, ?_⟩
  rw [ite_ind, ind_pos]

theorem nonempty_supp_saturated {α β γ δ : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ]
    (ha : Enum α) (hb : Enum β) (hc : Enum γ) (hd : Enum δ)
    (S : α × β × γ × δ → Prop) (hne : ∃ x, S x) :
    Supp (saturated (K := K)) α β γ δ S := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨s, hs⟩ := full_source (K := K) (enum_events S ha hb hc hd) ⟨x0, hx0⟩
  let p : α × β × γ × δ → K := fun x => s.sum fun z => if z.val = x then 1 else 0
  refine ⟨p, ⟨Subtype S, s, Subtype.val, fun _ => rfl⟩, fun x => ?_⟩
  have nn : ∀ z : Subtype S, (0 : K) ≤ if z.val = x then 1 else 0 := by
    intro z; rw [ite_ind]; exact ind_nonneg _
  change (0 : K) < s.sum (fun z => if z.val = x then 1 else 0) ↔ S x
  rw [sum_live_iff s _ nn]
  constructor
  · rintro ⟨z, _, hz⟩
    rw [ite_ind, ind_pos] at hz
    exact hz ▸ z.property
  · intro hx
    refine ⟨⟨x, hx⟩, hs ⟨x, hx⟩, ?_⟩
    rw [ite_ind, ind_pos]

-- Every support of panel (g) is nonempty, hence a support of saturated.
theorem panelG_supp_nonempty {α β γ δ : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ] (S : α × β × γ × δ → Prop)
    (hS : Supp (panelG (K := K)) α β γ δ S) : ∃ x, S x := by
  obtain ⟨p, ⟨m, hm⟩, hs⟩ := hS
  obtain ⟨w, hw⟩ := live_exists m.w
  obtain ⟨j, hj⟩ := live_exists m.eb
  obtain ⟨u, hu⟩ := live_exists m.u
  obtain ⟨i, hi⟩ := live_exists m.ea
  obtain ⟨l, hl⟩ := live_exists m.ed
  obtain ⟨v, hv⟩ := live_exists m.v
  obtain ⟨k, hk⟩ := live_exists m.ec
  let x := m.out w j u i l v k
  refine ⟨x, (hs x).mp ?_⟩
  rw [← hm x]
  simp only [PanelG.law, ite_ind]
  have n7 : ∀ w' j' u' i' l' v' k', (0 : K) ≤ ind (m.out w' j' u' i' l' v' k' = x) :=
    fun _ _ _ _ _ _ _ => ind_nonneg _
  have n6 := fun w' j' u' i' l' v' => sum_nonneg m.ec _ (n7 w' j' u' i' l' v')
  have n5 := fun w' j' u' i' l' => sum_nonneg m.v _ (n6 w' j' u' i' l')
  have n4 := fun w' j' u' i' => sum_nonneg m.ed _ (n5 w' j' u' i')
  have n3 := fun w' j' u' => sum_nonneg m.ea _ (n4 w' j' u')
  have n2 := fun w' j' => sum_nonneg m.u _ (n3 w' j')
  have n1 := fun w' => sum_nonneg m.eb _ (n2 w')
  exact (sum_live_iff m.w _ n1).mpr ⟨w, hw,
    (sum_live_iff m.eb _ (n2 w)).mpr ⟨j, hj,
      (sum_live_iff m.u _ (n3 w j)).mpr ⟨u, hu,
        (sum_live_iff m.ea _ (n4 w j u)).mpr ⟨i, hi,
          (sum_live_iff m.ed _ (n5 w j u i)).mpr ⟨l, hl,
            (sum_live_iff m.v _ (n6 w j u i l)).mpr ⟨v, hv,
              (sum_live_iff m.ec _ (n7 w j u i l v)).mpr ⟨k, hk, ind_pos.mpr rfl⟩⟩⟩⟩⟩⟩⟩

/-! === 6. Main results === -/

/-- At every tuple of finite alphabets the two structures have the same supports. -/
theorem same_supports {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] (ha : Enum α) (hb : Enum β) (hc : Enum γ) (hd : Enum δ)
    (S : α × β × γ × δ → Prop) :
    Supp (saturated (K := K)) α β γ δ S ↔ Supp (panelG (K := K)) α β γ δ S :=
  ⟨fun h => panelG_every_support ha hb hc hd S (saturated_supp_nonempty S h),
    fun h => nonempty_supp_saturated ha hb hc hd S (panelG_supp_nonempty S h)⟩

/-- Conjecture 3, as printed, fails for the saturated structure and panel (g). -/
theorem conjecture3_false : ¬ Conjecture3 (saturated (K := K)) panelG := by
  intro h
  obtain ⟨α,β,γ,δ,_,_,_,_,ha,hb,hc,hd,no⟩ := h ⟨Fin 3,Bool,Fin 3,Fin 3,inferInstance,
    inferInstance,inferInstance,inferInstance,enum_three,enum_bool,enum_three,enum_three,
    fun incl => star_excluded (incl star star_in_saturated)⟩
  exact no fun S hS => (same_supports ha hb hc hd S).mp hS

/-- The equality reading fails for the same pair. -/
theorem equality_reading_false : ¬ EqualityReading (saturated (K := K)) panelG := fun h =>
  star_excluded ((h (fun _ _ _ _ _ _ _ _ ha hb hc hd S => same_supports ha hb hc hd S)
    (Fin 3) Bool (Fin 3) (Fin 3) enum_three enum_bool enum_three enum_three star).mp
      star_in_saturated)

/-- Both versions already fail at the single choice of alphabet sizes (3, 2, 3, 3): the supports
agree there, and the laws differ. -/
theorem single_size_false :
    (∀ S, Supp (saturated (K := K)) (Fin 3) Bool (Fin 3) (Fin 3) S ↔
      Supp (panelG (K := K)) (Fin 3) Bool (Fin 3) (Fin 3) S) ∧
    ¬ LawIncl (saturated (K := K)) panelG (Fin 3) Bool (Fin 3) (Fin 3) :=
  ⟨same_supports enum_three enum_bool enum_three enum_three,
    fun incl => star_excluded (incl star star_in_saturated)⟩

/-- The rational numbers are an instance, so the assumptions on `K` can be met. -/
theorem rational_case : ¬ Conjecture3 (saturated (K := Rat)) panelG ∧
    ¬ EqualityReading (saturated (K := Rat)) panelG :=
  ⟨conjecture3_false,equality_reading_false⟩

end Conjecture3Reduced
