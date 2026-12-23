import Std

/-!
Refutation of Conjecture 3 (Interpretation B) in Lean 4

Self-contained formal proof that the directional profile converse of Eq. (9)
(Conjecture 3 of Maciel Ansanelli, Wolfe & Spekkens, 2026,
"The Observational Partial Order of Causal Structures with Latent Variables")
fails for two 4-node canonical pDAGs over any ordered field `K` with finite
latent sources:

* **Comparator `G₀`** (`Comparator`): arrows `B → C`, `B → D`, `C → D`,
  one latent `L = {A, C, D}`, and an independent private error at every visible
  node (`A ⊥ B`).
* **Panel `(g)` of Figure 32** (`PanelG`): arrows `A → B`, `B → C`, `B → D`,
  `C → D`, latents `U = {A, D}`, `V = {A, C}`, `W = {B, C, D}`, and an
  independent private error at every visible node.

Main theorem (`Conjecture3.not_interpB`):
1. `supports_incl`: at every finite visible cardinality tuple `(α, β, γ, δ)`,
   every support realizable by `G₀` is also realizable by `PanelG`.
2. `star_realized`: the 6-atom uniform three-label coin law `star`
   (`A ~ Unif({0,1,2})`, independent fair coin `B`, `(C,D) = (0,A)` if `B = false`
   and `(A,0)` if `B = true`) is realizable by `G₀`.
3. `star_excluded`: `star` is not realizable by `PanelG` for any finite latent
   cardinalities.
-/

namespace Conjecture3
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

/-- Standard small sources: point mass, fair coin, uniform triple, and uniform on any nonempty list. -/
def unitSource : Source K Unit :=
  ⟨[()], fun _ => 1, by intro; grind, by simp only [weighted]; grind⟩

theorem unit_sum (f : Unit → K) : (unitSource (K := K)).sum f = f () := by
  simp only [Source.sum, unitSource, weighted]; grind

def half : Source K Bool :=
  ⟨[false, true], fun _ => 1 / 2, by intro; grind, by simp only [weighted]; grind⟩

def third : Source K (Fin 3) :=
  ⟨[0, 1, 2], fun _ => 1 / 3, by intro; grind, by simp only [weighted]; grind⟩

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

/-! === 2. Observational models, Conjecture 3 (Interpretation B), `PanelG`, and `Comparator` === -/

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

/-- Interpretation B of Conjecture 3 (profile converse of Eq. (9)):
element-wise inclusion of supports at every finite alphabet tuple implies
element-wise inclusion of laws at every finite alphabet tuple. -/
def InterpB (G G' : Model K) : Prop :=
  (∀ (α β γ δ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ],
    Enum α → Enum β → Enum γ → Enum δ → SuppIncl G G' α β γ δ) →
  ∀ (α β γ δ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ],
    Enum α → Enum β → Enum γ → Enum δ → LawIncl G G' α β γ δ

/-- Definition 5 for Panel `(g)` of Figure 32:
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

/-- Definition 5 for Comparator `G₀`:
arrows `B → C`, `B → D`, `C → D`; one latent `L = {A, C, D}`;
independent private error at every visible node (so `A ⊥ B`). -/
structure Comparator (K α β γ δ : Type) [Field K] [LE K] where
  L : Type
  EA : Type
  EB : Type
  EC : Type
  ED : Type
  l : Source K L
  ea : Source K EA
  eb : Source K EB
  ec : Source K EC
  ed : Source K ED
  A : L → EA → α
  B : EB → β
  C : β → L → EC → γ
  D : β → γ → L → ED → δ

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

def Comparator.out (m : Comparator K α β γ δ) (l : m.L) (i : m.EA) (j : m.EB) (k : m.EC)
    (n : m.ED) : α × β × γ × δ :=
  let b := m.B j
  let c := m.C b l k
  (m.A l i, b, c, m.D b c l n)

def Comparator.law [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (m : Comparator K α β γ δ) (x : α × β × γ × δ) : K :=
  m.l.sum fun l => m.ea.sum fun i => m.eb.sum fun j => m.ec.sum fun k => m.ed.sum fun n =>
    if m.out l i j k n = x then 1 else 0
end Laws

def panelG : Model K := fun α β γ δ _ _ _ _ p =>
  ∃ m : PanelG K α β γ δ, ∀ x, m.law x = p x

def comparator : Model K := fun α β γ δ _ _ _ _ p =>
  ∃ m : Comparator K α β γ δ, ∀ x, m.law x = p x

/-! === 3. The six-atom separating law `star` and its realization in `G₀` === -/

/-- `A ~ Unif({0,1,2})`, independent fair coin `B`; `(C,D) = (0,A)` if `B = false`, `(A,0)` if `B = true`. -/
def Good : Fin 3 × Bool × Fin 3 × Fin 3 → Prop
  | (a, false, c, d) => c = 0 ∧ d = a
  | (a, true, c, d) => c = a ∧ d = 0

instance : DecidablePred Good := fun ⟨a, b, c, d⟩ => by
  cases b <;> (simp only [Good]; infer_instance)

def star (x : Fin 3 × Bool × Fin 3 × Fin 3) : K :=
  if Good x then 1 / 6 else 0

def starModel : Comparator K (Fin 3) Bool (Fin 3) (Fin 3) :=
  ⟨Fin 3, Unit, Bool, Unit, Unit, third, unitSource, half, unitSource, unitSource,
    fun l _ => l, fun j => j, fun b l _ => if b then l else 0, fun b _ l _ => if b then 0 else l⟩

theorem star_realized : comparator (K := K) (Fin 3) Bool (Fin 3) (Fin 3) star := by
  refine ⟨starModel, ?_⟩
  rintro ⟨a, b, c, d⟩
  simp only [Comparator.law, starModel, Comparator.out, Source.sum, unitSource, third, half,
    weighted, star]
  revert a b c d
  have e : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  intro a b c d
  rcases e a with rfl | rfl | rfl <;> rcases e c with rfl | rfl | rfl <;>
    rcases e d with rfl | rfl | rfl <;> cases b <;> simp [Good] <;> grind

/-! === 4. Exclusion of `star` from `PanelG` === -/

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

/-! === 5. Universal support inclusion `S(G₀) ⊆ S(PanelG)` === -/

section Supports
variable {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem full_source {T : Type} (en : Enum T) (t : T) : ∃ s : Source K T, ∀ x, Live s x := by
  obtain ⟨xs, h⟩ := en
  obtain ⟨s, e, p⟩ := positive_source (K := K) xs (List.length_pos_of_mem (h t))
  exact ⟨s, fun x => ⟨e ▸ h x, p x⟩⟩

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
theorem enum_events (S : α × β × γ × δ → Prop) (ha : Enum α) (hb : Enum β) (hc : Enum γ)
    (hd : Enum δ) : Enum {x // S x} := by
  classical
  obtain ⟨as, ha⟩ := ha; obtain ⟨bs, hb⟩ := hb; obtain ⟨cs, hc⟩ := hc; obtain ⟨ds, hd⟩ := hd
  refine ⟨(cross as (cross bs (cross cs ds))).filterMap
    (fun x => if h : S x then some ⟨x, h⟩ else none), ?_⟩
  rintro ⟨⟨a, b, c, d⟩, h⟩
  rw [List.mem_filterMap]
  exact ⟨(a, b, c, d), mem_cross (ha a) (mem_cross (hb b) (mem_cross (hc c) (hd d))), by simp [h]⟩

/-- Lift deterministic local response tables on full-support finite sources into `PanelG`. -/
theorem from_table {T Z : Type} (st : Source K T) (sz : Source K Z)
    (ht : ∀ t, Live st t) (hz : ∀ z, Live sz z)
    (a : T → T → α) (b : α → Z → β) (c : β → T → Z → γ) (d : β → γ → T → Z → δ)
    (S : α × β × γ × δ → Prop)
    (h : ∀ x, S x ↔ ∃ u v z, (let i := a u v; let j := b i z; let k := c j v z
      (i, j, k, d j k u z)) = x) :
    Supp (panelG (K := K)) α β γ δ S := by
  let m : PanelG K α β γ δ :=
    ⟨T, T, Z, Unit, Unit, Unit, Unit, st, st, sz, unitSource, unitSource, unitSource, unitSource,
      fun u v _ => a u v, fun x z _ => b x z, fun y v z _ => c y v z, fun y k u z _ => d y k u z⟩
  refine ⟨m.law, ⟨m, fun _ => rfl⟩, fun x => ?_⟩
  have e : m.law x = sz.sum fun z => st.sum fun u => st.sum fun v =>
      ind ((let i := a u v; let j := b i z; let k := c j v z; (i, j, k, d j k u z)) = x) := by
    simp only [PanelG.law, ite_ind, m, unit_sum]
    rfl
  rw [e, h x]
  rw [sum_live_iff _ _ fun _ => sum_nonneg _ _ fun _ => sum_nonneg _ _ fun _ => ind_nonneg _]
  constructor
  · rintro ⟨z, _, p⟩
    obtain ⟨u, _, p⟩ := (sum_live_iff _ _ fun _ => sum_nonneg _ _ fun _ => ind_nonneg _).mp p
    obtain ⟨v, _, p⟩ := (sum_live_iff _ _ fun _ => ind_nonneg _).mp p
    exact ⟨u, v, z, ind_pos.mp p⟩
  · rintro ⟨u, v, z, p⟩
    refine ⟨z, hz z, (sum_live_iff _ _ fun _ => sum_nonneg _ _ fun _ => ind_nonneg _).mpr
      ⟨u, ht u, (sum_live_iff _ _ fun _ => ind_nonneg _).mpr ⟨v, ht v, ind_pos.mpr p⟩⟩⟩

/-- Every nonempty support with rectangular `(A, B)` projection is realized by `PanelG`. -/
theorem mixed_support (S : α × β × γ × δ → Prop) (ha : Enum α) (hb : Enum β) (hc : Enum γ)
    (hd : Enum δ) (x0 : {x // S x})
    (mix : ∀ x y : {x // S x}, ∃ c d, S (x.val.1, y.val.2.1, c, d)) :
    Supp (panelG (K := K)) α β γ δ S := by
  classical
  let Ev := {x // S x}
  have en : Enum Ev := enum_events S ha hb hc hd
  obtain ⟨sz, hz⟩ := full_source (K := K) en x0
  by_cases one : ∀ x y : Ev, x.val.2.1 = y.val.2.1
  · -- Case 1: one value of B. V supplies C; U supplies a table C ↦ event for (A, D).
    let tab : Ev → γ → Ev := fun e c =>
      if e.val.2.2.1 = c then e
      else if h : ∃ f : Ev, f.val.2.2.1 = c then Classical.choose h else e
    have ht : ∀ e v : Ev, (tab e v.val.2.2.1).val.2.2.1 = v.val.2.2.1 := by
      intro e v
      have ex : ∃ f : Ev, f.val.2.2.1 = v.val.2.2.1 := ⟨v, rfl⟩
      by_cases q : e.val.2.2.1 = v.val.2.2.1
      · simp only [tab, q, if_true]
      · simp only [tab, q, if_false, ex, dif_pos]
        exact Classical.choose_spec ex
    refine from_table sz sz hz hz (fun u v => (tab u v.val.2.2.1).val.1)
      (fun _ _ => x0.val.2.1) (fun _ v _ => v.val.2.2.1)
      (fun _ c u _ => (tab u c).val.2.2.2) S fun x => ⟨?_, ?_⟩
    · intro hx
      refine ⟨⟨x, hx⟩, ⟨x, hx⟩, x0, ?_⟩
      have t : tab ⟨x, hx⟩ x.2.2.1 = ⟨x, hx⟩ := by simp only [tab, if_true]
      have b := one x0 ⟨x, hx⟩
      simp only [t]
      simp only at b
      rw [b]
    · rintro ⟨u, v, z, rfl⟩
      have h := (tab u v.val.2.2.1).property
      have b := one x0 (tab u v.val.2.2.1)
      have c := ht u v
      simp only
      rw [b]
      have := h
      revert this
      generalize tab u v.val.2.2.1 = f at *
      rw [← c]
      exact id
  · -- Case 2: ≥ 2 values of B. Off the diagonal A = r, and W isolates r via B.
    have two : ∀ b : β, ∃ y : Ev, y.val.2.1 ≠ b := by
      intro b
      apply Classical.byContradiction
      intro no
      have all : ∀ y : Ev, y.val.2.1 = b :=
        fun y => Classical.byContradiction fun h => no ⟨y, h⟩
      exact one fun x y => (all x).trans (all y).symm
    let oth : β → Ev := fun b => Classical.choose (two b)
    have hoth : ∀ b, (oth b).val.2.1 ≠ b := fun b => Classical.choose_spec (two b)
    let r : α := x0.val.1
    let pick : Ev → Ev → Ev → γ × δ := fun t e f =>
      if t.val.1 = e.val.1 ∧ t.val.2.1 = f.val.2.1 then (t.val.2.2.1, t.val.2.2.2)
      else (Classical.choose (mix e f), Classical.choose (Classical.choose_spec (mix e f)))
    have hpick : ∀ t e f, S (e.val.1, f.val.2.1, (pick t e f).1, (pick t e f).2) := by
      intro t e f
      by_cases q : t.val.1 = e.val.1 ∧ t.val.2.1 = f.val.2.1
      · simp only [pick, q, and_self, if_true]
        rw [← q.1, ← q.2]
        exact t.property
      · simp only [pick, q, if_false]
        exact Classical.choose_spec (Classical.choose_spec (mix e f))
    let fr : Ev → Ev := fun t => if t.val.1 = r then t else oth t.val.2.1
    let fo : Ev → Ev := fun t => if t.val.1 = r then oth t.val.2.1 else t
    have ne : ∀ t, (fr t).val.2.1 ≠ (fo t).val.2.1 := by
      intro t
      by_cases q : t.val.1 = r
      · simp only [fr, fo, q, if_true]; exact (hoth _).symm
      · simp only [fr, fo, q, if_false]; exact hoth _
    have enT : Enum (Ev × Bool) := by
      obtain ⟨xs, h⟩ := en
      exact ⟨cross xs [false, true], fun ⟨x, b⟩ => mem_cross (h x) (by cases b <;> simp)⟩
    obtain ⟨st, ht⟩ := full_source (K := K) enT (x0, false)
    refine from_table st sz ht hz (fun u v => if u = v then u.1.val.1 else r)
      (fun x t => if x = r then (fr t).val.2.1 else (fo t).val.2.1)
      (fun y v t => if y = (fr t).val.2.1 then (pick t x0 (fr t)).1 else (pick t v.1 (fo t)).1)
      (fun y _ u t => if y = (fr t).val.2.1 then (pick t x0 (fr t)).2 else (pick t u.1 (fo t)).2)
      S fun x => ⟨?_, ?_⟩
    · intro hx
      let t : Ev := ⟨x, hx⟩
      by_cases q : x.1 = r
      · refine ⟨(t, false), (t, true), t, ?_⟩
        have f : fr t = t := by simp only [fr, t, q, if_true]
        have p : pick t x0 t = (x.2.2.1, x.2.2.2) := by
          simp only [pick, t]; rw [if_pos ⟨q, trivial⟩]
        have n : ¬ ((t, false) : Ev × Bool) = (t, true) := by simp
        simp only [n, if_false, if_true, f, p]
        simp only [t, ← q]
      · refine ⟨(t, false), (t, false), t, ?_⟩
        have f : fo t = t := by simp only [fo, t, q, if_false]
        have p : pick t t t = (x.2.2.1, x.2.2.2) := by
          simp only [pick, t, and_self, if_true]
        have n : ¬ t.val.2.1 = (fr t).val.2.1 := by
          have := ne t; rw [f] at this; exact this.symm
        have q' : ¬ t.val.1 = r := q
        simp only [if_true, q', if_false, f, n, p]
        rfl
    · rintro ⟨u, v, t, rfl⟩
      by_cases q : (if u = v then u.1.val.1 else r) = r
      · simp only [q, if_true]
        exact hpick t x0 (fr t)
      · have uv : u = v := by
          apply Classical.byContradiction
          intro n; exact q (by simp only [n, if_false])
        subst uv
        simp only [if_true] at q ⊢
        have n := (ne t).symm
        simp only [q, if_false, n]
        exact hpick t u.1 (fo t)

/-- In `G₀`, `A` and `B` are independent, so every `G₀`-support is mixed and hence a `PanelG`-support. -/
theorem supports_incl (ha : Enum α) (hb : Enum β) (hc : Enum γ) (hd : Enum δ) :
    SuppIncl (comparator (K := K)) panelG α β γ δ := by
  rintro S ⟨p, ⟨m, hm⟩, hs⟩
  have key : ∀ x, S x ↔ ∃ l i j k n, Live m.l l ∧ Live m.ea i ∧ Live m.eb j ∧ Live m.ec k ∧
      Live m.ed n ∧ m.out l i j k n = x := by
    intro x
    rw [← hs x, ← hm x]
    simp only [Comparator.law, ite_ind]
    have n5 : ∀ l i j k n, (0 : K) ≤ ind (m.out l i j k n = x) := fun _ _ _ _ _ => ind_nonneg _
    have n4 := fun l i j k => sum_nonneg m.ed _ (n5 l i j k)
    have n3 := fun l i j => sum_nonneg m.ec _ (n4 l i j)
    have n2 := fun l i => sum_nonneg m.eb _ (n3 l i)
    have n1 := fun l => sum_nonneg m.ea _ (n2 l)
    rw [sum_live_iff _ _ n1]
    constructor
    · rintro ⟨l, hl, q⟩
      obtain ⟨i, hi, q⟩ := (sum_live_iff _ _ (n2 l)).mp q
      obtain ⟨j, hj, q⟩ := (sum_live_iff _ _ (n3 l i)).mp q
      obtain ⟨k, hk, q⟩ := (sum_live_iff _ _ (n4 l i j)).mp q
      obtain ⟨n, hn, q⟩ := (sum_live_iff _ _ (n5 l i j k)).mp q
      exact ⟨l, i, j, k, n, hl, hi, hj, hk, hn, ind_pos.mp q⟩
    · rintro ⟨l, i, j, k, n, hl, hi, hj, hk, hn, q⟩
      exact ⟨l, hl, (sum_live_iff _ _ (n2 l)).mpr ⟨i, hi, (sum_live_iff _ _ (n3 l i)).mpr
        ⟨j, hj, (sum_live_iff _ _ (n4 l i j)).mpr ⟨k, hk, (sum_live_iff _ _ (n5 l i j k)).mpr
          ⟨n, hn, ind_pos.mpr q⟩⟩⟩⟩⟩
  obtain ⟨l, hl⟩ := live_exists m.l
  obtain ⟨i, hi⟩ := live_exists m.ea
  obtain ⟨j, hj⟩ := live_exists m.eb
  obtain ⟨k, hk⟩ := live_exists m.ec
  obtain ⟨n, hn⟩ := live_exists m.ed
  refine mixed_support S ha hb hc hd ⟨_, (key _).mpr ⟨l, i, j, k, n, hl, hi, hj, hk, hn, rfl⟩⟩ ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨l, i, _, k, n, hl, hi, _, hk, hn, rfl⟩ := (key x).mp hx
  obtain ⟨_, _, j, _, _, _, _, hj, _, _, rfl⟩ := (key y).mp hy
  exact ⟨_, _, (key _).mpr ⟨l, i, j, k, n, hl, hi, hj, hk, hn, rfl⟩⟩

end Supports

/-! === 6. Main Theorem === -/

/-- Interpretation B of Conjecture 3 fails for `(G₀, panel (g))` over any ordered field `K`. -/
theorem not_interpB : ¬ InterpB (comparator (K := K)) panelG := fun h =>
  star_excluded (h (fun _ _ _ _ _ _ _ _ ha hb hc hd => supports_incl ha hb hc hd)
    (Fin 3) Bool (Fin 3) (Fin 3) enum_three enum_bool enum_three enum_three star star_realized)

/-- Concrete instantiation over `Rat` (confirming non-vacuity of the ordered-field hypotheses). -/
theorem not_interpB_rat : ¬ InterpB (comparator (K := Rat)) panelG :=
  not_interpB

end Conjecture3
